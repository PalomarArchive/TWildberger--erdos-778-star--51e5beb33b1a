module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Erdos778

/-!
# Proof of Erdős Problem 778 Degree / Star-Building Game Variants

The public definitions and theorem statements below are copied verbatim from `Challenge.lean`
and discharged by the kernel-verified proofs in `Erdos778.lean`.
-/

@[expose] public section

open Filter

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

open scoped Classical in
/-- Alice wins the degree game `Star(n)`: one edge per turn each, and Alice wins if the maximum
degree of her graph is strictly larger than that of Bob's graph. -/
def AliceWinsStar (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).maxDegree < (graphOf red).maxDegree

/--
If Alice wins the degree game on $K_n$ for some $n \ge 3$, then Bob wins it on $K_{n+1}$ and on
$K_{n+2}$ [MaSp24, Propositions 9 and 10].
-/
theorem erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) := by
  have hfw : ∀ {m p q : ℕ} {win : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
      (fuel : ℕ) (turn : Bool) (red blue : Finset (Sym2 (Fin m))),
      FirstWins m p q win fuel turn red blue =
        Erdos778Proof.FirstWins m p q win fuel turn red blue := by
    intro m p q win fuel
    induction fuel with
    | zero =>
      intro turn red blue
      rfl
    | succ fuel ih =>
      intro turn red blue
      unfold FirstWins Erdos778Proof.FirstWins
      dsimp only
      by_cases hfree : boardEdges m \ (red ∪ blue) = ∅
      · simp only [hfree, ↓reduceIte]
      · simp only [hfree, ↓reduceIte]
        cases turn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact propext (forall_congr' fun S =>
            imp_congr_right fun _ => imp_congr_right fun _ => by rw [ih])
        · simp only [↓reduceIte]
          exact propext (exists_congr fun S =>
            and_congr_right fun _ => and_congr_right fun _ => by rw [ih])
  have hstar : ∀ m : ℕ, AliceWinsStar m = Erdos778Proof.AliceWinsStar m := fun m =>
    hfw _ _ _ _
  rw [hstar n] at h
  rw [hstar (n + 1), hstar (n + 2)]
  exact Erdos778Proof.star_succ hn h

/--
The set of $n$ for which Bob wins the degree game on $K_n$ has lower density at least $2/3$
[MaSp24, Theorem 2].
-/
theorem erdos_778.variants.star_density :
    2 / 3 ≤ {n | ¬ AliceWinsStar n}.lowerDensity := by
  have hfw : ∀ {m p q : ℕ} {win : Finset (Sym2 (Fin m)) → Finset (Sym2 (Fin m)) → Prop}
      (fuel : ℕ) (turn : Bool) (red blue : Finset (Sym2 (Fin m))),
      FirstWins m p q win fuel turn red blue =
        Erdos778Proof.FirstWins m p q win fuel turn red blue := by
    intro m p q win fuel
    induction fuel with
    | zero =>
      intro turn red blue
      rfl
    | succ fuel ih =>
      intro turn red blue
      unfold FirstWins Erdos778Proof.FirstWins
      dsimp only
      by_cases hfree : boardEdges m \ (red ∪ blue) = ∅
      · simp only [hfree, ↓reduceIte]
      · simp only [hfree, ↓reduceIte]
        cases turn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact propext (forall_congr' fun S =>
            imp_congr_right fun _ => imp_congr_right fun _ => by rw [ih])
        · simp only [↓reduceIte]
          exact propext (exists_congr fun S =>
            and_congr_right fun _ => and_congr_right fun _ => by rw [ih])
  have hset : {n : ℕ | ¬ AliceWinsStar n} = {n : ℕ | ¬ Erdos778Proof.AliceWinsStar n} := by
    ext n
    exact not_congr (iff_of_eq (hfw _ _ _ _))
  have hld : ∀ S : Set ℕ, S.lowerDensity = Erdos778Proof.lowerDensity S := fun _ => rfl
  rw [hset, hld]
  exact Erdos778Proof.star_density

end Erdos778
