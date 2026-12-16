# Erdős Problem 778 — Formalization of the Degree / Star-Building Game (`star_succ` & `star_density`)

**Authors:** Tyler Wildberger and Anugya Sood (*Hebrew University of Jerusalem*)¹

> ¹ *This research was supported by the Israel Science Foundation within the MAPATZ program (Grant No. 399/23).*

An unconditional, `sorry`-free, custom-axiom-free, and `native_decide`-free **Lean 4** formalization proving both degree-game (`Star(n)`) theorems of [Erdős Problem 778](https://www.erdosproblems.com/778) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean) (`FormalConjectures/ErdosProblems/778.lean`), formalizing Section 3 (*The star-building game*: Propositions 9 and 10 and Theorem 2) of Malekshahian and Spiro ([arXiv:2410.18304](https://arxiv.org/abs/2410.18304)).

## Main Theorems

Alice and Bob alternately claim unclaimed edges of $K_n$ (`Fin n`), Alice colouring one edge red per turn and Bob colouring one edge blue per turn, with Alice moving first (`FirstWins n 1 1`). Alice wins the degree / star-building game `Star(n)` (`Erdos778.AliceWinsStar n`) if, once all $\binom{n}{2}$ edges are coloured, the maximum degree of the red graph strictly exceeds the maximum degree of the blue graph: $\Delta(G_B) < \Delta(G_R)$.

We prove both formal statements verbatim in stock `Mathlib`:

```lean
theorem Erdos778.erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2)

theorem Erdos778.erdos_778.variants.star_density :
    2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity
```

## Proof Architecture & Game-Theoretic Refinements

1. **Fuel Invariance, Edge-Transitivity & Strict Turn-Alternation Nash Monotonicity (`Section 2`):**
   Informal strategy-stealing arguments on Maker–Breaker / impartial sub-boards often phrase sub-board exhaustion as *"skipping a turn"* or *"claiming an arbitrary dummy edge."* Under the formal minimax recursion `Erdos778.FirstWins n 1 1`, neither player can pass while unclaimed edges remain. We prove a general two-board **Nash Monotonicity Theorem** (`WinFrom_mono`) over `(free₁.card + free₂.card)` under the sole invariant $R_1 \subseteq R_2 \land B_2 \subseteq B_1$ (handling asymmetric early termination of either board via `WinFrom_of_cov_le`), together with $S_n$-equivariance (`WinFrom_permEdges`), showing that if Alice wins `Star(n)`, then *every* opening edge $e_0 \in E(K_n)$ is a winning first move (`WinFrom_first_any`).
2. **Proposition 9 (`AliceWinsStar n → ¬ AliceWinsStar (n + 1)` for $n \ge 3$, `Section 4`):**
   After Alice opens with $e_1 = \{u, v\}$ on $K_{n+1}$, Bob isolates $v$ outside $V(K_n) = V(K_{n+1}) \setminus \{v\}$ (`Fin.succAboveOrderEmb`), claims an opening edge inside $K_n$ to assume Player 1's winning strategy on `Star(n)`, and pairs any subsequent red edge incident to $v$ with another free edge incident to $v$. When either sub-board exhausts first, `WinFrom_mono` and `pull_union_outer` preserve the coupled invariant $r_v \le b_v + 2$ together with $\Delta(G'_R) < \Delta(G'_B)$ on $K_n$. Using `degree_add_degree_eq_pred` ($\deg'_R(u) + \deg'_B(u) = n - 1$), we discharge both $2 \Delta(G'_B) \ge n + 1$ and the tight regular boundary $2 \Delta(G'_B) = n$ uniformly without parity or floor case-splits: in the tight case, every vertex $u \in V(K_n)$ satisfies $\deg'_B(u) = \Delta(G'_B)$, and $b_v \ge 1$ supplies a blue neighbour $u$ of $v$ with $\deg_B(u) = \Delta(G'_B) + 1 \ge r_v$.
3. **Proposition 10 (`AliceWinsStar n → ¬ AliceWinsStar (n + 2)` for $n \ge 3$, `Section 5`):**
   We construct a unified **Coupled Involution-Pairing Engine** (`bob_wins_paired_from`) for any sub-board $K_n \hookrightarrow K_{n+2}$ (`pairOutEmb`) and fixed-point-free involution $\pi : P \to P$ on $P \subseteq E(K_{n+2}) \setminus E(K_n)$, and prove a shared inner-vertex degree bound (`inner_degrees_le_maxDegree_blue`) covering every inner vertex whenever at most one vertex $y \in V(K_n)$ lacks a blue cross-edge to $\{v_1, v_2\}$. Across the opening 4 half-moves, every response $e_2$ by Alice on Move 3 (triangle, star at $a$, path at $b$, path at $c$, or disjoint matching) reduces cleanly to one of the two 4-edge configurations $S_3$ (`bob_wins_S3`) or $S_4$ (`bob_wins_S4`) of Malekshahian–Spiro (Figure 7).
4. **Theorem 2 (`2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity`, `Section 6`):**
   By `star_succ`, every consecutive triple $\{3j + 3, 3j + 4, 3j + 5\}$ ($j \ge 0$) contains at least two wins for Bob (`card_bob_wins_triple`), yielding at least $2k$ wins below $3k + 3$ (`card_bob_wins_prefix`) and the explicit partial-density bound $\mathrm{partialDensity}(b) \ge \frac{2}{3} - \frac{10}{3b}$ for all $b \ge 6$, whose `Filter.atTop.liminf` is $\ge 2/3$.

## Specification Boundary & Six-Kernel Verification (`lake comparator --paranoid`)

- `Challenge.lean` imports stock `Mathlib` exclusively and copies `Set.partialDensity`, `Set.lowerDensity`, and the `Erdos778` degree-game declarations verbatim from `google-deepmind/formal-conjectures`.
- `comparator.json` omits `definition_names` (permitting zero definition holes and enforcing full definitional equality across both `Erdos778.erdos_778.variants.star_succ` and `Erdos778.erdos_778.variants.star_density`) and restricts `permitted_axioms` to `["propext", "Quot.sound", "Classical.choice"]`.
- `Audit.lean` enforces a compile-time `collectAxioms` check on both theorems and a compile-time byte-prefix template guard confirming `Solution.lean` matches `Challenge.lean` verbatim up to `:= by`.
- Verified across all six proof checkers bundled with `leanprover/lean4:v4.36.0`:
  1. `leanchecker --fresh Solution` (fresh C++ reference kernel replay)
  2. `leanchecker-paranoid` (`lake comparator --paranoid`)
  3. `lean4lean` (self-hosted Lean-in-Lean typechecker via `lake comparator --paranoid`)
  4. `nanoda_bin` (independent Rust kernel via `lake comparator --paranoid`)
  5. `con-leche` (independent verified fold checker via `lake comparator --paranoid`)
  6. `con-ron` (independent verified external kernel via `lake comparator --paranoid`)

## Reproducing the Build & Six-Kernel Audit

```bash
lake exe cache get
lake build
lake env leanchecker --fresh Solution
# Linux (with bubblewrap sandbox):
./scripts/verify-comparator.sh
lake comparator --paranoid
# macOS (local author audit without Linux bubblewrap):
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```
