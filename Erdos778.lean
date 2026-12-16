module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Self-Contained Lean 4 Proofs of `erdos_778.variants.star_succ` and `star_density`

Authors: Tyler Wildberger and Anugya Sood (Hebrew University of Jerusalem).
Acknowledgements: Supported in part by the Israel Science Foundation within the MAPATZ program
(Grant No. 399/23).

Formalizes Propositions 9 and 10 and Theorem 2 of Malekshahian and Spiro (`arXiv:2410.18304`,
Section 3: *The star-building game*), resolving both degree-game variants of Erdős Problem 778
in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/778.lean`) with zero
`sorry`s, zero custom axioms, and zero `native_decide` compiler-trust axioms.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos778Proof

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ partialDensity S A b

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

def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

open scoped Classical in
def AliceWinsStar (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).maxDegree < (graphOf red).maxDegree

/-! ## Section 1: Basic Board, Graph, and Degree Lemmas -/

section GraphBasics

open scoped Classical

def starWin (n : ℕ) (red blue : Finset (Sym2 (Fin n))) : Prop :=
  (graphOf blue).maxDegree < (graphOf red).maxDegree

lemma mem_boardEdges_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ boardEdges n ↔ ¬ e.IsDiag := by
  simp [boardEdges]

lemma mk_mem_boardEdges_iff {n : ℕ} {u v : Fin n} :
    s(u, v) ∈ boardEdges n ↔ u ≠ v := by
  rw [mem_boardEdges_iff, Sym2.mk_isDiag_iff]

lemma graphOf_adj {n : ℕ} {s : Finset (Sym2 (Fin n))} {u v : Fin n} :
    (graphOf s).Adj u v ↔ s(u, v) ∈ s ∧ u ≠ v := by
  simp [graphOf, SimpleGraph.fromEdgeSet_adj]

lemma neighborFinset_graphOf_eq {n : ℕ} (s : Finset (Sym2 (Fin n))) (u : Fin n) :
    (graphOf s).neighborFinset u = Finset.univ.filter (fun v => s(u, v) ∈ s ∧ u ≠ v) := by
  ext v
  simp [SimpleGraph.mem_neighborFinset]

lemma degree_graphOf_eq {n : ℕ} (s : Finset (Sym2 (Fin n))) (u : Fin n) :
    (graphOf s).degree u = (Finset.univ.filter (fun v => s(u, v) ∈ s ∧ u ≠ v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_graphOf_eq]

lemma degree_graphOf_mono {n : ℕ} {s₁ s₂ : Finset (Sym2 (Fin n))} (h : s₁ ⊆ s₂) (u : Fin n) :
    (graphOf s₁).degree u ≤ (graphOf s₂).degree u := by
  rw [degree_graphOf_eq, degree_graphOf_eq]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨h hv.1, hv.2⟩

lemma maxDegree_graphOf_mono {n : ℕ} {s₁ s₂ : Finset (Sym2 (Fin n))} (h : s₁ ⊆ s₂) :
    (graphOf s₁).maxDegree ≤ (graphOf s₂).maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  exact (degree_graphOf_mono h u).trans ((graphOf s₂).degree_le_maxDegree u)

lemma starWin_mono {n : ℕ} {r₁ r₂ b₁ b₂ : Finset (Sym2 (Fin n))}
    (hr : r₁ ⊆ r₂) (hb : b₂ ⊆ b₁) (hw : starWin n r₁ b₁) :
    starWin n r₂ b₂ :=
  lt_of_le_of_lt (maxDegree_graphOf_mono hb) (lt_of_lt_of_le hw (maxDegree_graphOf_mono hr))

lemma degree_add_degree_eq_pred {n : ℕ} {r b : Finset (Sym2 (Fin n))}
    (hcov : boardEdges n ⊆ r ∪ b) (hdisj : Disjoint r b) (u : Fin n) :
    (graphOf r).degree u + (graphOf b).degree u = n - 1 := by
  rw [degree_graphOf_eq, degree_graphOf_eq]
  have hdisj_f : Disjoint
      (Finset.univ.filter (fun v : Fin n => s(u, v) ∈ r ∧ u ≠ v))
      (Finset.univ.filter (fun v : Fin n => s(u, v) ∈ b ∧ u ≠ v)) := by
    rw [Finset.disjoint_filter]
    intro v _ hr' hb'
    exact Finset.disjoint_left.mp hdisj hr'.1 hb'.1
  rw [← Finset.card_union_of_disjoint hdisj_f]
  have hunion :
      Finset.univ.filter (fun v : Fin n => s(u, v) ∈ r ∧ u ≠ v) ∪
      Finset.univ.filter (fun v : Fin n => s(u, v) ∈ b ∧ u ≠ v) =
      Finset.univ.erase u := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne.symm
    · intro hvu
      have hmem : s(u, v) ∈ boardEdges n := mk_mem_boardEdges_iff.mpr hvu.symm
      rcases Finset.mem_union.mp (hcov hmem) with hr' | hb'
      · exact Or.inl ⟨hr', hvu.symm⟩
      · exact Or.inr ⟨hb', hvu.symm⟩
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]

end GraphBasics

/-! ## Section 2: `FirstWins` Fuel Invariance, Permutations, and Nash Monotonicity -/

section GameEngine

open scoped Classical

lemma sdiff_union_right_singleton {α : Type*} [DecidableEq α] (B R S : Finset α) (e : α) :
    B \ (R ∪ (S ∪ {e})) = (B \ (R ∪ S)).erase e := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
  tauto

lemma sdiff_union_left_singleton {α : Type*} [DecidableEq α] (B R S : Finset α) (e : α) :
    B \ ((R ∪ {e}) ∪ S) = (B \ (R ∪ S)).erase e := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
  tauto

lemma FirstWins_one_one_step {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop}
    (fuel : ℕ) (turn : Bool) (red blue : Finset (Sym2 (Fin n))) :
    FirstWins n 1 1 win (fuel + 1) turn red blue ↔
      let free := boardEdges n \ (red ∪ blue)
      if free = ∅ then win red blue
      else if turn then
        ∃ e ∈ free, FirstWins n 1 1 win fuel false (red ∪ {e}) blue
      else
        ∀ e ∈ free, FirstWins n 1 1 win fuel true red (blue ∪ {e}) := by
  dsimp [FirstWins]
  split_ifs with hfree hturn
  · rfl
  · have hpos : 1 ≤ (boardEdges n \ (red ∪ blue)).card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
    have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 := Nat.min_eq_left hpos
    rw [hmin]
    constructor
    · rintro ⟨S, hSsub, hScard, hfw⟩
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
      exact ⟨e, hSsub (Finset.mem_singleton_self e), hfw⟩
    · rintro ⟨e, he, hfw⟩
      exact ⟨{e}, Finset.singleton_subset_iff.mpr he, Finset.card_singleton e, hfw⟩
  · have hpos : 1 ≤ (boardEdges n \ (red ∪ blue)).card :=
      Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
    have hmin : min 1 (boardEdges n \ (red ∪ blue)).card = 1 := Nat.min_eq_left hpos
    rw [hmin]
    constructor
    · intro hall e he
      exact hall {e} (Finset.singleton_subset_iff.mpr he) (Finset.card_singleton e)
    · intro hall S hSsub hScard
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
      exact hall e (hSsub (Finset.mem_singleton_self e))

lemma FirstWins_fuel_eq {n : ℕ} {win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop} :
    ∀ (k : ℕ) {f₁ f₂ : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))},
      (boardEdges n \ (red ∪ blue)).card = k → k ≤ f₁ → k ≤ f₂ →
      (FirstWins n 1 1 win f₁ turn red blue ↔ FirstWins n 1 1 win f₂ turn red blue)
  | 0, f₁, f₂, turn, red, blue, hk, _, _ => by
    have hfree : boardEdges n \ (red ∪ blue) = ∅ := Finset.card_eq_zero.mp hk
    cases f₁ <;> cases f₂ <;> dsimp only [FirstWins] <;> simp only [hfree, ↓reduceIte]
  | k + 1, f₁, f₂, turn, red, blue, hk, hf₁, hf₂ => by
    cases f₁ with
    | zero => omega
    | succ f₁ =>
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        have hfree : boardEdges n \ (red ∪ blue) ≠ ∅ := by
          intro h; rw [h, Finset.card_empty] at hk; omega
        rw [FirstWins_one_one_step, FirstWins_one_one_step]
        simp only [hfree, ↓reduceIte]
        cases turn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine forall₂_congr fun e he => ?_
          have hk' : (boardEdges n \ (red ∪ (blue ∪ {e}))).card = k := by
            rw [sdiff_union_right_singleton, Finset.card_erase_of_mem he, hk]; omega
          exact FirstWins_fuel_eq k hk' (by omega) (by omega)
        · simp only [↓reduceIte]
          refine exists_congr fun e => and_congr_right fun he => ?_
          have hk' : (boardEdges n \ ((red ∪ {e}) ∪ blue)).card = k := by
            rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he, hk]; omega
          exact FirstWins_fuel_eq k hk' (by omega) (by omega)

def WinFrom (n : ℕ) (turn : Bool) (red blue : Finset (Sym2 (Fin n))) : Prop :=
  FirstWins n 1 1 (starWin n) (boardEdges n \ (red ∪ blue)).card turn red blue

lemma AliceWinsStar_iff_WinFrom (n : ℕ) :
    AliceWinsStar n ↔ WinFrom n true ∅ ∅ := by
  unfold AliceWinsStar BiasedFirstWins WinFrom starWin
  have h : boardEdges n \ (∅ ∪ ∅) = boardEdges n := by simp
  rw [h]

lemma WinFrom_of_empty {n : ℕ} {turn : Bool} {red blue : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (red ∪ blue) = ∅) :
    WinFrom n turn red blue ↔ starWin n red blue := by
  unfold WinFrom
  rw [hfree, Finset.card_empty]
  rfl

lemma WinFrom_true_of_nonempty {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (red ∪ blue) ≠ ∅) :
    WinFrom n true red blue ↔
      ∃ e ∈ boardEdges n \ (red ∪ blue), WinFrom n false (red ∪ {e}) blue := by
  unfold WinFrom
  set free := boardEdges n \ (red ∪ blue)
  have hpos : 0 < free.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, FirstWins_one_one_step]
  simp only [show boardEdges n \ (red ∪ blue) ≠ ∅ from hfree, ↓reduceIte]
  refine exists_congr fun e => and_congr_right fun he => ?_
  have hk' : (boardEdges n \ ((red ∪ {e}) ∪ blue)).card = k := by
    rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he, hk]; omega
  rw [← hk']

lemma WinFrom_false_of_nonempty {n : ℕ} {red blue : Finset (Sym2 (Fin n))}
    (hfree : boardEdges n \ (red ∪ blue) ≠ ∅) :
    WinFrom n false red blue ↔
      ∀ e ∈ boardEdges n \ (red ∪ blue), WinFrom n true red (blue ∪ {e}) := by
  unfold WinFrom
  set free := boardEdges n \ (red ∪ blue)
  have hpos : 0 < free.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, FirstWins_one_one_step]
  simp only [show boardEdges n \ (red ∪ blue) ≠ ∅ from hfree, ↓reduceIte, Bool.false_eq_true]
  refine forall₂_congr fun e he => ?_
  have hk' : (boardEdges n \ (red ∪ (blue ∪ {e}))).card = k := by
    rw [sdiff_union_right_singleton, Finset.card_erase_of_mem he, hk]; omega
  rw [← hk']

lemma WinFrom_of_cov_le {n : ℕ} :
    ∀ (k : ℕ) {turn : Bool} {r₁ b₁ r₂ b₂ : Finset (Sym2 (Fin n))},
      (boardEdges n \ (r₂ ∪ b₂)).card = k →
      boardEdges n ⊆ r₁ ∪ b₁ →
      r₁ ⊆ r₂ → b₂ ⊆ b₁ →
      starWin n r₁ b₁ →
      WinFrom n turn r₂ b₂
  | 0, turn, r₁, b₁, r₂, b₂, hk, _, hr, hb, hw => by
    rw [WinFrom_of_empty (Finset.card_eq_zero.mp hk)]
    exact starWin_mono hr hb hw
  | k + 1, turn, r₁, b₁, r₂, b₂, hk, hcov, hr, hb, hw => by
    have hfree₂ : boardEdges n \ (r₂ ∪ b₂) ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at hk; omega
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hfree₂
    cases turn
    · rw [WinFrom_false_of_nonempty hfree₂]
      intro f hf
      have hf_b₁ : f ∈ b₁ := by
        have hfb : f ∈ boardEdges n := (Finset.mem_sdiff.mp hf).1
        have hnot : f ∉ r₂ ∪ b₂ := (Finset.mem_sdiff.mp hf).2
        have hnot_r₁ : f ∉ r₁ := fun h => hnot (Finset.mem_union_left _ (hr h))
        rcases Finset.mem_union.mp (hcov hfb) with h1 | h1
        · exact (hnot_r₁ h1).elim
        · exact h1
      have hk' : (boardEdges n \ (r₂ ∪ (b₂ ∪ {f}))).card = k := by
        rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf, hk]; omega
      exact WinFrom_of_cov_le k hk' hcov hr
        (Finset.union_subset hb (Finset.singleton_subset_iff.mpr hf_b₁)) hw
    · rw [WinFrom_true_of_nonempty hfree₂]
      refine ⟨e, he, ?_⟩
      have hk' : (boardEdges n \ ((r₂ ∪ {e}) ∪ b₂)).card = k := by
        rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he, hk]; omega
      exact WinFrom_of_cov_le k hk' hcov (hr.trans Finset.subset_union_left) hb hw

lemma WinFrom_mono_aux {n : ℕ} :
    ∀ (m : ℕ) {turn : Bool} {r₁ b₁ r₂ b₂ : Finset (Sym2 (Fin n))},
      (boardEdges n \ (r₁ ∪ b₁)).card + (boardEdges n \ (r₂ ∪ b₂)).card ≤ m →
      r₁ ⊆ r₂ → b₂ ⊆ b₁ →
      WinFrom n turn r₁ b₁ →
      WinFrom n turn r₂ b₂
  | 0, turn, r₁, b₁, r₂, b₂, hm, hr, hb, hw => by
    have h1 : boardEdges n \ (r₁ ∪ b₁) = ∅ := Finset.card_eq_zero.mp (by omega)
    have h2 : boardEdges n \ (r₂ ∪ b₂) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [WinFrom_of_empty h1] at hw
    rw [WinFrom_of_empty h2]
    exact starWin_mono hr hb hw
  | m + 1, turn, r₁, b₁, r₂, b₂, hm, hr, hb, hw => by
    by_cases hfree₁ : boardEdges n \ (r₁ ∪ b₁) = ∅
    · rw [WinFrom_of_empty hfree₁] at hw
      have hcov₁ : boardEdges n ⊆ r₁ ∪ b₁ := Finset.sdiff_eq_empty_iff_subset.mp hfree₁
      exact WinFrom_of_cov_le _ rfl hcov₁ hr hb hw
    · have hpos₁ : 0 < (boardEdges n \ (r₁ ∪ b₁)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree₁)
      by_cases hfree₂ : boardEdges n \ (r₂ ∪ b₂) = ∅
      · have hcov₂ : boardEdges n ⊆ r₂ ∪ b₂ := Finset.sdiff_eq_empty_iff_subset.mp hfree₂
        cases turn
        · rw [WinFrom_false_of_nonempty hfree₁] at hw
          obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hfree₁
          have hm' : (boardEdges n \ (r₁ ∪ (b₁ ∪ {f}))).card + (boardEdges n \ (r₂ ∪ b₂)).card ≤ m := by
            rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf]; omega
          have hw' := WinFrom_mono_aux m hm' hr (hb.trans Finset.subset_union_left) (hw f hf)
          rw [WinFrom_of_empty hfree₂] at hw' ⊢
          exact hw'
        · rw [WinFrom_true_of_nonempty hfree₁] at hw
          obtain ⟨e, he, hwe⟩ := hw
          have he_r₂ : e ∈ r₂ := by
            have heb : e ∈ boardEdges n := (Finset.mem_sdiff.mp he).1
            have hnot_b₁ : e ∉ b₁ := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ h)
            have hnot_b₂ : e ∉ b₂ := fun h => hnot_b₁ (hb h)
            rcases Finset.mem_union.mp (hcov₂ heb) with h1 | h1
            · exact h1
            · exact (hnot_b₂ h1).elim
          have hm' : (boardEdges n \ ((r₁ ∪ {e}) ∪ b₁)).card + (boardEdges n \ (r₂ ∪ b₂)).card ≤ m := by
            rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he]; omega
          have hw' := WinFrom_mono_aux m hm'
            (Finset.union_subset hr (Finset.singleton_subset_iff.mpr he_r₂)) hb hwe
          rw [WinFrom_of_empty hfree₂] at hw' ⊢
          exact hw'
      · have hpos₂ : 0 < (boardEdges n \ (r₂ ∪ b₂)).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree₂)
        cases turn
        · rw [WinFrom_false_of_nonempty hfree₁] at hw
          rw [WinFrom_false_of_nonempty hfree₂]
          intro f hf₂
          by_cases hf₁ : f ∈ boardEdges n \ (r₁ ∪ b₁)
          · have hm' : (boardEdges n \ (r₁ ∪ (b₁ ∪ {f}))).card +
                (boardEdges n \ (r₂ ∪ (b₂ ∪ {f}))).card ≤ m := by
              rw [sdiff_union_right_singleton, sdiff_union_right_singleton,
                Finset.card_erase_of_mem hf₁, Finset.card_erase_of_mem hf₂]; omega
            exact WinFrom_mono_aux m hm' hr (Finset.union_subset_union_left hb) (hw f hf₁)
          · have hf_b₁ : f ∈ b₁ := by
              have hfb : f ∈ boardEdges n := (Finset.mem_sdiff.mp hf₂).1
              have hnot_r₂ : f ∉ r₂ := fun h => (Finset.mem_sdiff.mp hf₂).2 (Finset.mem_union_left _ h)
              have hnot_r₁ : f ∉ r₁ := fun h => hnot_r₂ (hr h)
              by_contra hnot_b₁
              exact hf₁ (Finset.mem_sdiff.mpr ⟨hfb, by simp [hnot_r₁, hnot_b₁]⟩)
            obtain ⟨f', hf'⟩ := Finset.nonempty_iff_ne_empty.mpr hfree₁
            have hm' : (boardEdges n \ (r₁ ∪ (b₁ ∪ {f'}))).card +
                (boardEdges n \ (r₂ ∪ (b₂ ∪ {f}))).card ≤ m := by
              rw [sdiff_union_right_singleton, sdiff_union_right_singleton,
                Finset.card_erase_of_mem hf', Finset.card_erase_of_mem hf₂]; omega
            have hb' : b₂ ∪ {f} ⊆ b₁ ∪ {f'} :=
              (Finset.union_subset hb (Finset.singleton_subset_iff.mpr hf_b₁)).trans
                Finset.subset_union_left
            exact WinFrom_mono_aux m hm' hr hb' (hw f' hf')
        · rw [WinFrom_true_of_nonempty hfree₁] at hw
          rw [WinFrom_true_of_nonempty hfree₂]
          obtain ⟨e, he₁, hwe⟩ := hw
          by_cases he₂ : e ∈ boardEdges n \ (r₂ ∪ b₂)
          · refine ⟨e, he₂, ?_⟩
            have hm' : (boardEdges n \ ((r₁ ∪ {e}) ∪ b₁)).card +
                (boardEdges n \ ((r₂ ∪ {e}) ∪ b₂)).card ≤ m := by
              rw [sdiff_union_left_singleton, sdiff_union_left_singleton,
                Finset.card_erase_of_mem he₁, Finset.card_erase_of_mem he₂]; omega
            exact WinFrom_mono_aux m hm' (Finset.union_subset_union_left hr) hb hwe
          · have he_r₂ : e ∈ r₂ := by
              have heb : e ∈ boardEdges n := (Finset.mem_sdiff.mp he₁).1
              have hnot_b₁ : e ∉ b₁ := fun h => (Finset.mem_sdiff.mp he₁).2 (Finset.mem_union_right _ h)
              have hnot_b₂ : e ∉ b₂ := fun h => hnot_b₁ (hb h)
              by_contra hnot_r₂
              exact he₂ (Finset.mem_sdiff.mpr ⟨heb, by simp [hnot_r₂, hnot_b₂]⟩)
            obtain ⟨e', he'⟩ := Finset.nonempty_iff_ne_empty.mpr hfree₂
            refine ⟨e', he', ?_⟩
            have hm' : (boardEdges n \ ((r₁ ∪ {e}) ∪ b₁)).card +
                (boardEdges n \ ((r₂ ∪ {e'}) ∪ b₂)).card ≤ m := by
              rw [sdiff_union_left_singleton, sdiff_union_left_singleton,
                Finset.card_erase_of_mem he₁, Finset.card_erase_of_mem he']; omega
            have hr' : r₁ ∪ {e} ⊆ r₂ ∪ {e'} :=
              (Finset.union_subset hr (Finset.singleton_subset_iff.mpr he_r₂)).trans
                Finset.subset_union_left
            exact WinFrom_mono_aux m hm' hr' hb hwe

lemma WinFrom_mono {n : ℕ} {turn : Bool} {r₁ b₁ r₂ b₂ : Finset (Sym2 (Fin n))}
    (hr : r₁ ⊆ r₂) (hb : b₂ ⊆ b₁) (hw : WinFrom n turn r₁ b₁) :
    WinFrom n turn r₂ b₂ :=
  WinFrom_mono_aux _ le_rfl hr hb hw

/-- Vertex permutation action on edge sets. -/
def permEdges {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  s.map ⟨Sym2.map π, Sym2.map.injective π.injective⟩

lemma mem_permEdges_iff {n : ℕ} (π : Equiv.Perm (Fin n)) {s : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} :
    e ∈ permEdges π s ↔ Sym2.map π.symm e ∈ s := by
  simp only [permEdges, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : Sym2.map π.symm (Sym2.map π a) = a := by
      induction a using Sym2.ind with | _ x y => simp
    rwa [this]
  · intro h
    refine ⟨Sym2.map π.symm e, h, ?_⟩
    induction e using Sym2.ind with | _ x y => simp

lemma permEdges_boardEdges {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permEdges π (boardEdges n) = boardEdges n := by
  ext e
  rw [mem_permEdges_iff]
  induction e using Sym2.ind with
  | _ u v => simp

lemma permEdges_union {n : ℕ} (π : Equiv.Perm (Fin n)) (s t : Finset (Sym2 (Fin n))) :
    permEdges π (s ∪ t) = permEdges π s ∪ permEdges π t := by
  ext e; simp [mem_permEdges_iff]

lemma permEdges_sdiff {n : ℕ} (π : Equiv.Perm (Fin n)) (s t : Finset (Sym2 (Fin n))) :
    permEdges π (s \ t) = permEdges π s \ permEdges π t := by
  ext e; simp [mem_permEdges_iff]

lemma permEdges_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    permEdges π {e} = {Sym2.map π e} := by
  simp [permEdges]

def graphIsoPermEdges {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Sym2 (Fin n))) :
    graphOf s ≃g graphOf (permEdges π s) where
  toEquiv := π
  map_rel_iff' := by
    intro u v
    simp only [graphOf_adj, ne_eq, π.injective.ne_iff]
    have hmem : s(π u, π v) ∈ permEdges π s ↔ s(u, v) ∈ s := by
      rw [mem_permEdges_iff]
      simp
    rw [hmem]

lemma starWin_permEdges {n : ℕ} (π : Equiv.Perm (Fin n)) {r b : Finset (Sym2 (Fin n))} :
    starWin n (permEdges π r) (permEdges π b) ↔ starWin n r b := by
  unfold starWin
  rw [← (graphIsoPermEdges π b).maxDegree_eq, ← (graphIsoPermEdges π r).maxDegree_eq]

lemma WinFrom_permEdges {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) {turn : Bool} {r b : Finset (Sym2 (Fin n))},
      (boardEdges n \ (r ∪ b)).card = k →
      WinFrom n turn r b →
      WinFrom n turn (permEdges π r) (permEdges π b)
  | 0, turn, r, b, hk, hw => by
    have hfree : boardEdges n \ (r ∪ b) = ∅ := Finset.card_eq_zero.mp hk
    have hfree' : boardEdges n \ (permEdges π r ∪ permEdges π b) = ∅ := by
      rw [← permEdges_union, ← permEdges_boardEdges π, ← permEdges_sdiff, hfree]
      simp [permEdges]
    rw [WinFrom_of_empty hfree] at hw
    rw [WinFrom_of_empty hfree', starWin_permEdges]
    exact hw
  | k + 1, turn, r, b, hk, hw => by
    have hfree : boardEdges n \ (r ∪ b) ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at hk; omega
    have hcard' : (boardEdges n \ (permEdges π r ∪ permEdges π b)).card = k + 1 := by
      rw [← permEdges_union, ← permEdges_boardEdges π, ← permEdges_sdiff]
      simpa [permEdges] using hk
    have hfree' : boardEdges n \ (permEdges π r ∪ permEdges π b) ≠ ∅ := by
      intro h; rw [h, Finset.card_empty] at hcard'; omega
    cases turn
    · rw [WinFrom_false_of_nonempty hfree] at hw
      rw [WinFrom_false_of_nonempty hfree']
      intro e' he'
      have he_pre : Sym2.map π.symm e' ∈ boardEdges n \ (r ∪ b) := by
        rw [← mem_permEdges_iff π, permEdges_sdiff, permEdges_boardEdges, permEdges_union]
        exact he'
      have hk_pre : (boardEdges n \ (r ∪ (b ∪ {Sym2.map π.symm e'}))).card = k := by
        rw [sdiff_union_right_singleton, Finset.card_erase_of_mem he_pre, hk]; omega
      have hih := WinFrom_permEdges π k hk_pre (hw _ he_pre)
      have hmap_eq : Sym2.map π (Sym2.map π.symm e') = e' := by
        induction e' using Sym2.ind with | _ x y => simp
      rw [permEdges_union, permEdges_singleton, hmap_eq] at hih
      exact hih
    · rw [WinFrom_true_of_nonempty hfree] at hw
      rw [WinFrom_true_of_nonempty hfree']
      obtain ⟨e, he, hwe⟩ := hw
      have he' : Sym2.map π e ∈ boardEdges n \ (permEdges π r ∪ permEdges π b) := by
        rw [← permEdges_union, ← permEdges_boardEdges π, ← permEdges_sdiff, mem_permEdges_iff]
        have : Sym2.map π.symm (Sym2.map π e) = e := by
          induction e using Sym2.ind with | _ x y => simp
        rwa [this]
      refine ⟨Sym2.map π e, he', ?_⟩
      have hk_pre : (boardEdges n \ ((r ∪ {e}) ∪ b)).card = k := by
        rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he, hk]; omega
      have hih := WinFrom_permEdges π k hk_pre hwe
      rw [permEdges_union, permEdges_singleton] at hih
      exact hih

/-- By edge-transitivity of $K_n$, if Alice wins `Star(n)` then *every* opening edge `e₀` in
`boardEdges n` is a winning opening move for Player 1. -/
lemma WinFrom_first_any {n : ℕ} (hwin : AliceWinsStar n) {e₀ : Sym2 (Fin n)}
    (he₀ : e₀ ∈ boardEdges n) :
    WinFrom n false {e₀} ∅ := by
  rw [AliceWinsStar_iff_WinFrom] at hwin
  have hne : boardEdges n \ (∅ ∪ ∅) ≠ ∅ := by
    simp only [Finset.union_idempotent, Finset.sdiff_empty]
    exact Finset.nonempty_iff_ne_empty.mp ⟨e₀, he₀⟩
  rw [WinFrom_true_of_nonempty hne] at hwin
  obtain ⟨e₁, he₁, hwe₁⟩ := hwin
  simp only [Finset.union_idempotent, Finset.sdiff_empty, Finset.empty_union] at he₁ hwe₁
  induction e₀ using Sym2.ind with
  | _ u₁ u₂ =>
    induction e₁ using Sym2.ind with
    | _ a b =>
      have hu : u₁ ≠ u₂ := mk_mem_boardEdges_iff.mp he₀
      have hab : a ≠ b := mk_mem_boardEdges_iff.mp he₁
      let π₁ : Equiv.Perm (Fin n) := Equiv.swap a u₁
      let π₂ : Equiv.Perm (Fin n) := Equiv.swap (π₁ b) u₂
      let π : Equiv.Perm (Fin n) := π₁.trans π₂
      have hπa : π a = u₁ := by
        dsimp [π, π₁, π₂]
        rw [Equiv.swap_apply_left]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h
          have : Equiv.swap a u₁ b = Equiv.swap a u₁ a := by rw [← h, Equiv.swap_apply_left]
          exact hab (Equiv.injective _ this).symm
        · exact hu
      have hπb : π b = u₂ := by
        dsimp [π, π₂]
        exact Equiv.swap_apply_left (π₁ b) u₂
      have hih := WinFrom_permEdges π _ rfl hwe₁
      have hempty : permEdges π ∅ = ∅ := by simp [permEdges]
      have hsingle : permEdges π {s(a, b)} = {s(u₁, u₂)} := by
        rw [permEdges_singleton]
        change {s(π a, π b)} = {s(u₁, u₂)}
        rw [hπa, hπb]
      rwa [hempty, hsingle] at hih

end GameEngine

/-! ## Section 3: Sub-Board Embeddings $K_n \hookrightarrow K_N$ -/

section SubBoard

open scoped Classical

def embedEdge {n N : ℕ} (ι : Fin n ↪ Fin N) : Sym2 (Fin n) ↪ Sym2 (Fin N) :=
  ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩

@[simp]
lemma embedEdge_mk {n N : ℕ} (ι : Fin n ↪ Fin N) (x y : Fin n) :
    embedEdge ι s(x, y) = s(ι x, ι y) := rfl

def innerEdges {n N : ℕ} (ι : Fin n ↪ Fin N) : Finset (Sym2 (Fin N)) :=
  (boardEdges n).map (embedEdge ι)

def outerEdges {n N : ℕ} (ι : Fin n ↪ Fin N) : Finset (Sym2 (Fin N)) :=
  boardEdges N \ innerEdges ι

def pull {n N : ℕ} (ι : Fin n ↪ Fin N) (E : Finset (Sym2 (Fin N))) : Finset (Sym2 (Fin n)) :=
  (boardEdges n).filter (fun e => embedEdge ι e ∈ E)

lemma embedEdge_mem_boardEdges {n N : ℕ} (ι : Fin n ↪ Fin N) {e : Sym2 (Fin n)}
    (he : e ∈ boardEdges n) :
    embedEdge ι e ∈ boardEdges N := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := mk_mem_boardEdges_iff.mp he
    exact mk_mem_boardEdges_iff.mpr (ι.injective.ne hxy)

lemma innerEdges_subset_boardEdges {n N : ℕ} (ι : Fin n ↪ Fin N) :
    innerEdges ι ⊆ boardEdges N := by
  intro e he
  simp only [innerEdges, Finset.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact embedEdge_mem_boardEdges ι he₀

lemma pull_empty {n N : ℕ} (ι : Fin n ↪ Fin N) :
    pull ι ∅ = ∅ := by
  simp [pull]

lemma pull_union_inner {n N : ℕ} (ι : Fin n ↪ Fin N) (E : Finset (Sym2 (Fin N)))
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n) :
    pull ι (E ∪ {embedEdge ι e₀}) = pull ι E ∪ {e₀} := by
  ext x
  simp only [pull, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨hx, hE | rfl⟩
    · exact Or.inl ⟨hx, hE⟩
    · exact Or.inr rfl
  · rintro (⟨hx, hE⟩ | rfl)
    · exact ⟨hx, Or.inl hE⟩
    · exact ⟨he₀, Or.inr rfl⟩

lemma pull_union_outer {n N : ℕ} (ι : Fin n ↪ Fin N) (E : Finset (Sym2 (Fin N)))
    {e : Sym2 (Fin N)} (he : e ∉ innerEdges ι) :
    pull ι (E ∪ {e}) = pull ι E := by
  ext x
  simp only [pull, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  refine ⟨fun ⟨hx, h⟩ => ⟨hx, ?_⟩, fun ⟨hx, h⟩ => ⟨hx, Or.inl h⟩⟩
  rcases h with hE | heq
  · exact hE
  · exfalso
    apply he
    rw [← heq]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩

lemma pull_disjoint {n N : ℕ} (ι : Fin n ↪ Fin N) {R B : Finset (Sym2 (Fin N))}
    (h : Disjoint R B) :
    Disjoint (pull ι R) (pull ι B) := by
  rw [Finset.disjoint_left]
  intro e heR heB
  simp only [pull, Finset.mem_filter] at heR heB
  exact Finset.disjoint_left.mp h heR.2 heB.2

lemma pull_cov {n N : ℕ} (ι : Fin n ↪ Fin N) {R B : Finset (Sym2 (Fin N))}
    (hcov : innerEdges ι ⊆ R ∪ B) :
    boardEdges n ⊆ pull ι R ∪ pull ι B := by
  intro e he
  have hmem : embedEdge ι e ∈ innerEdges ι := Finset.mem_map.mpr ⟨e, he, rfl⟩
  rcases Finset.mem_union.mp (hcov hmem) with hR | hB
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hR⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hB⟩)

lemma map_sdiff_pull {n N : ℕ} (ι : Fin n ↪ Fin N) (R B : Finset (Sym2 (Fin N))) :
    (boardEdges n \ (pull ι B ∪ pull ι R)).map (embedEdge ι) =
      innerEdges ι \ (R ∪ B) := by
  ext e
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_union, innerEdges, pull,
    Finset.mem_filter]
  constructor
  · rintro ⟨e₀, ⟨he₀, hnot⟩, rfl⟩
    refine ⟨⟨e₀, he₀, rfl⟩, fun h => hnot ?_⟩
    rcases h with hR | hB
    · exact Or.inr ⟨he₀, hR⟩
    · exact Or.inl ⟨he₀, hB⟩
  · rintro ⟨⟨e₀, he₀, rfl⟩, hnot⟩
    refine ⟨e₀, ⟨he₀, fun h => hnot ?_⟩, rfl⟩
    rcases h with ⟨_, hB⟩ | ⟨_, hR⟩
    · exact Or.inr hB
    · exact Or.inl hR

/-- Exact vertex-degree decomposition on $K_N$ into inner $K_n$-degree plus outsider edges. -/
lemma degree_embed_eq {n N : ℕ} (ι : Fin n ↪ Fin N) (E : Finset (Sym2 (Fin N))) (x : Fin n) :
    let W := Finset.univ.filter (fun w : Fin N => ∀ y : Fin n, ι y ≠ w)
    (graphOf E).degree (ι x) =
      (graphOf (pull ι E)).degree x + (W.filter (fun w => s(ι x, w) ∈ E)).card := by
  intro W
  rw [degree_graphOf_eq, degree_graphOf_eq]
  let inBase := Finset.univ.filter (fun y : Fin n => s(x, y) ∈ pull ι E ∧ x ≠ y)
  let inSet := inBase.map ι
  let outSet := W.filter (fun w : Fin N => s(ι x, w) ∈ E)
  have hdisj : Disjoint inSet outSet := by
    rw [Finset.disjoint_left]
    intro w hwin hwout
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hwin
    have hW := (Finset.mem_filter.mp (Finset.mem_filter.mp hwout).1).2
    exact hW y rfl
  have heq : Finset.univ.filter (fun w : Fin N => s(ι x, w) ∈ E ∧ ι x ≠ w) = inSet ∪ outSet := by
    ext w
    rw [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨_, hE, hne⟩
      by_cases hw : ∃ y : Fin n, ι y = w
      · obtain ⟨y, rfl⟩ := hw
        have hxy : x ≠ y := fun h => hne (congrArg ι h)
        apply Or.inl
        refine Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hxy⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨mk_mem_boardEdges_iff.mpr hxy, hE⟩
      · apply Or.inr
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hE⟩
        intro y hy
        exact hw ⟨y, hy⟩
    · rintro (h_in | h_out)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h_in
        obtain ⟨_, hpull, hxy⟩ := Finset.mem_filter.mp hy
        have hE : s(ι x, ι y) ∈ E := (Finset.mem_filter.mp hpull).2
        exact ⟨Finset.mem_univ _, hE, ι.injective.ne hxy⟩
      · obtain ⟨hwW, hE⟩ := Finset.mem_filter.mp h_out
        have hne_all := (Finset.mem_filter.mp hwW).2
        exact ⟨Finset.mem_univ _, hE, hne_all x⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map]

end SubBoard

/-! ## Section 4: Proposition 9 (`AliceWinsStar n → ¬ AliceWinsStar (n + 1)` for `3 ≤ n`) -/

section Prop9

open scoped Classical

abbrev succEmb {n : ℕ} (v : Fin (n + 1)) : Fin n ↪ Fin (n + 1) :=
  v.succAboveOrderEmb.toEmbedding

lemma notMem_innerEdges_succAbove {n : ℕ} (v : Fin (n + 1)) (u : Fin (n + 1)) :
    s(u, v) ∉ innerEdges (succEmb v) ∧
    s(v, u) ∉ innerEdges (succEmb v) := by
  have h1 : s(v, u) ∉ innerEdges (succEmb v) := by
    intro hmem
    obtain ⟨e₀, _, heq⟩ := Finset.mem_map.mp hmem
    induction e₀ using Sym2.ind with
    | _ p q =>
      rw [embedEdge_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact Fin.succAbove_ne v p hp
      · exact Fin.succAbove_ne v q hq
  exact ⟨by rwa [Sym2.eq_swap], h1⟩

lemma outerEdges_succAbove_card {n : ℕ} (v : Fin (n + 1)) :
    (outerEdges (succEmb v)).card = n := by
  let f : Fin n ↪ Sym2 (Fin (n + 1)) :=
    ⟨fun x => s(v, succEmb v x), fun x y h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (succEmb v).injective h2
      · exfalso
        exact Fin.succAbove_ne v y h1.symm⟩
  have hB : outerEdges (succEmb v) = Finset.univ.map f := by
    ext e
    rw [outerEdges, Finset.mem_sdiff, Finset.mem_map]
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · rintro ⟨hab_mem, hnot_in⟩
        have hab : a ≠ b := mk_mem_boardEdges_iff.mp hab_mem
        by_cases ha : a = v
        · subst ha
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hab.symm
          exact ⟨y, Finset.mem_univ _, rfl⟩
        · by_cases hb : b = v
          · subst hb
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
            exact ⟨x, Finset.mem_univ _, Sym2.eq_swap⟩
          · exfalso
            obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
            obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hb
            have hxy : x ≠ y := fun h => hab (congrArg (succEmb v) h)
            exact hnot_in (Finset.mem_map.mpr ⟨s(x, y), mk_mem_boardEdges_iff.mpr hxy, rfl⟩)
      · rintro ⟨x, _, hfx⟩
        rw [← hfx]
        exact ⟨mk_mem_boardEdges_iff.mpr (Fin.succAbove_ne v x).symm,
          (notMem_innerEdges_succAbove v (succEmb v x)).2⟩
  rw [hB, Finset.card_map, Finset.card_fin]

lemma degree_v_eq_outer_inter {n : ℕ} (v : Fin (n + 1)) {E : Finset (Sym2 (Fin (n + 1)))} :
    (graphOf E).degree v = (outerEdges (succEmb v) ∩ E).card := by
  rw [degree_graphOf_eq]
  apply Finset.card_bij (fun w _ => s(v, w))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr hw.2,
        (notMem_innerEdges_succAbove v w).2⟩, hw.1⟩
  · intro w₁ hw₁ w₂ _ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h'⟩
    · exact h
    · exact (hw₁.2 h'.symm).elim
  · intro e he
    obtain ⟨he_out, heE⟩ := Finset.mem_inter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := mk_mem_boardEdges_iff.mp (Finset.mem_sdiff.mp he_out).1
      by_cases ha : a = v
      · subst ha
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE, hab⟩, rfl⟩
      · by_cases hb : b = v
        · subst hb
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hab.symm⟩, Sym2.eq_swap⟩
          rwa [Sym2.eq_swap]
        · exfalso
          apply (Finset.mem_sdiff.mp he_out).2
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hb
          have hxy : x ≠ y := fun h => hab (congrArg (succEmb v) h)
          exact Finset.mem_map.mpr ⟨s(x, y), mk_mem_boardEdges_iff.mpr hxy, rfl⟩

/-- Terminal degree refutation for `Star(n + 1)`. -/
lemma bob_wins_succ_terminal {n : ℕ} (hn : 3 ≤ n) (v : Fin (n + 1))
    {red blue : Finset (Sym2 (Fin (n + 1)))}
    (hfree : boardEdges (n + 1) \ (red ∪ blue) = ∅)
    (hdisj : Disjoint red blue)
    (hwin : WinFrom n false (pull (succEmb v) blue) (pull (succEmb v) red))
    (hrv2 : (outerEdges (succEmb v) ∩ red).card ≤ (outerEdges (succEmb v) ∩ blue).card + 2) :
    ¬ WinFrom (n + 1) true red blue := by
  intro hAwin
  rw [WinFrom_of_empty hfree] at hAwin
  have hcov : boardEdges (n + 1) ⊆ red ∪ blue := Finset.sdiff_eq_empty_iff_subset.mp hfree
  have hcov_in : boardEdges n ⊆ pull (succEmb v) blue ∪ pull (succEmb v) red := by
    have := pull_cov (succEmb v) ((innerEdges_subset_boardEdges (succEmb v)).trans hcov)
    rwa [Finset.union_comm] at this
  have hfree_in : boardEdges n \ (pull (succEmb v) blue ∪ pull (succEmb v) red) = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr hcov_in
  rw [WinFrom_of_empty hfree_in] at hwin
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := (graphOf (pull (succEmb v) blue)).exists_maximal_degree_vertex
  have hgt_in :
      (graphOf (pull (succEmb v) red)).maxDegree < (graphOf (pull (succEmb v) blue)).degree z := by
    rw [← hz]; exact hwin
  have hW : Finset.univ.filter (fun w : Fin (n + 1) => ∀ y : Fin n, succEmb v y ≠ w) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hwv
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hwv
      exact hw y hy
    · intro hwv y
      rw [hwv]
      exact Fin.succAbove_ne v y
  have hdeg_non_v : ∀ x : Fin n,
      (graphOf red).degree (succEmb v x) ≤ (graphOf blue).maxDegree := by
    intro x
    have hx_red := degree_embed_eq (succEmb v) red x
    have hz_blue := degree_embed_eq (succEmb v) blue z
    dsimp only at hx_red hz_blue
    rw [hW] at hx_red hz_blue
    have hfilt_le :
        (({v} : Finset (Fin (n + 1))).filter (fun w => s(succEmb v x, w) ∈ red)).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx_in :
        (graphOf (pull (succEmb v) red)).degree x ≤ (graphOf (pull (succEmb v) red)).maxDegree :=
      (graphOf (pull (succEmb v) red)).degree_le_maxDegree x
    have hz_le : (graphOf blue).degree (succEmb v z) ≤ (graphOf blue).maxDegree :=
      (graphOf blue).degree_le_maxDegree (succEmb v z)
    omega
  have hB_part :
      (outerEdges (succEmb v) ∩ red).card + (outerEdges (succEmb v) ∩ blue).card = n := by
    have hdisjB : Disjoint (outerEdges (succEmb v) ∩ red) (outerEdges (succEmb v) ∩ blue) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisjB, ← Finset.inter_union_distrib_left]
    have hB_sub : outerEdges (succEmb v) ⊆ red ∪ blue :=
      (Finset.sdiff_subset : outerEdges (succEmb v) ⊆ boardEdges (n + 1)).trans hcov
    rw [Finset.inter_eq_left.mpr hB_sub, outerEdges_succAbove_card]
  have hdeg_v_le : (graphOf red).degree v ≤ (graphOf blue).maxDegree := by
    rw [degree_v_eq_outer_inter v]
    by_cases hbig : n + 1 ≤ 2 * (graphOf (pull (succEmb v) blue)).degree z
    · have hz_blue := degree_embed_eq (succEmb v) blue z
      dsimp only at hz_blue
      have hz_le : (graphOf blue).degree (succEmb v z) ≤ (graphOf blue).maxDegree :=
        (graphOf blue).degree_le_maxDegree (succEmb v z)
      omega
    · have hdisj_in : Disjoint (pull (succEmb v) blue) (pull (succEmb v) red) :=
        pull_disjoint (succEmb v) hdisj.symm
      have hsumz := degree_add_degree_eq_pred hcov_in hdisj_in z
      have hzr :
          (graphOf (pull (succEmb v) red)).degree z ≤ (graphOf (pull (succEmb v) red)).maxDegree :=
        (graphOf (pull (succEmb v) red)).degree_le_maxDegree z
      have hall_eq : ∀ u : Fin n, (graphOf (pull (succEmb v) blue)).degree u =
          (graphOf (pull (succEmb v) blue)).degree z := by
        intro u
        have hsum := degree_add_degree_eq_pred hcov_in hdisj_in u
        have hub : (graphOf (pull (succEmb v) blue)).degree u ≤
            (graphOf (pull (succEmb v) blue)).degree z := by
          rw [← hz]; exact (graphOf (pull (succEmb v) blue)).degree_le_maxDegree u
        have hur : (graphOf (pull (succEmb v) red)).degree u ≤
            (graphOf (pull (succEmb v) red)).maxDegree :=
          (graphOf (pull (succEmb v) red)).degree_le_maxDegree u
        omega
      have hbv_pos : 0 < (outerEdges (succEmb v) ∩ blue).card := by omega
      have hbv_deg : 0 < (graphOf blue).degree v := by
        rw [degree_v_eq_outer_inter v]; exact hbv_pos
      rw [degree_graphOf_eq] at hbv_deg
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hbv_deg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw.2.symm
      have hu_blue := degree_embed_eq (succEmb v) blue u
      dsimp only at hu_blue
      rw [hW] at hu_blue
      have hmem : s(succEmb v u, v) ∈ blue := by
        rw [Sym2.eq_swap]; exact hw.1
      have hfilt1 :
          (({v} : Finset (Fin (n + 1))).filter (fun w => s(succEmb v u, w) ∈ blue)).card = 1 := by
        have : ({v} : Finset (Fin (n + 1))).filter (fun w => s(succEmb v u, w) ∈ blue) = {v} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hmem⟩⟩
        rw [this, Finset.card_singleton]
      have hu_le : (graphOf blue).degree (succEmb v u) ≤ (graphOf blue).maxDegree :=
        (graphOf blue).degree_le_maxDegree (succEmb v u)
      have hu_eq := hall_eq u
      omega
  have hmax_le : (graphOf red).maxDegree ≤ (graphOf blue).maxDegree := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro u
    by_cases huv : u = v
    · subst huv; exact hdeg_v_le
    · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq huv
      exact hdeg_non_v x
  exact Nat.not_lt.mpr hmax_le hAwin

lemma inter_union_singleton_of_notMem {α : Type*} [DecidableEq α] {B S : Finset α} {e : α}
    (he : e ∉ B) :
    B ∩ (S ∪ {e}) = B ∩ S := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨hxB, h⟩ => ⟨hxB, h.resolve_right fun hxe => he (hxe ▸ hxB)⟩,
    fun ⟨hxB, hS⟩ => ⟨hxB, Or.inl hS⟩⟩

lemma card_inter_union_singleton_of_mem {α : Type*} [DecidableEq α] {B S : Finset α} {e : α}
    (heB : e ∈ B) (heS : e ∉ S) :
    (B ∩ (S ∪ {e})).card = (B ∩ S).card + 1 := by
  have : B ∩ (S ∪ {e}) = insert e (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    refine ⟨fun ⟨hxB, h⟩ => h.elim (fun hS => Or.inr ⟨hxB, hS⟩) Or.inl, ?_⟩
    rintro (hxe | ⟨hxB, hS⟩)
    · rw [hxe]; exact ⟨heB, Or.inr rfl⟩
    · exact ⟨hxB, Or.inl hS⟩
  rw [this, Finset.card_insert_of_notMem (by simp [heS])]

/-- Coupled second-player winning loop for `Star(n + 1)`. -/
lemma bob_wins_succ_from {n : ℕ} (hn : 3 ≤ n) (v : Fin (n + 1)) :
    ∀ (m : ℕ) {red blue : Finset (Sym2 (Fin (n + 1)))},
      (boardEdges (n + 1) \ (red ∪ blue)).card ≤ m →
      red ⊆ boardEdges (n + 1) →
      blue ⊆ boardEdges (n + 1) →
      Disjoint red blue →
      WinFrom n false (pull (succEmb v) blue) (pull (succEmb v) red) →
      (outerEdges (succEmb v) ∩ red).card ≤ (outerEdges (succEmb v) ∩ blue).card + 2 →
      (outerEdges (succEmb v) \ (red ∪ blue) ≠ ∅ →
        (outerEdges (succEmb v) ∩ red).card ≤ (outerEdges (succEmb v) ∩ blue).card + 1) →
      ¬ WinFrom (n + 1) true red blue
  | 0, red, blue, hm, _, _, hdisj, hwin, hrv2, _ =>
    bob_wins_succ_terminal hn v (Finset.card_eq_zero.mp (by omega)) hdisj hwin hrv2
  | m + 1, red, blue, hm, hred_sub, hblue_sub, hdisj, hwin, hrv2, hrv1 => by
    intro hAwin
    by_cases hfree : boardEdges (n + 1) \ (red ∪ blue) = ∅
    · exact bob_wins_succ_terminal hn v hfree hdisj hwin hrv2 hAwin
    · rw [WinFrom_true_of_nonempty hfree] at hAwin
      obtain ⟨e, he, hAwin'⟩ := hAwin
      have he_board : e ∈ boardEdges (n + 1) := (Finset.mem_sdiff.mp he).1
      have he_not : e ∉ red ∪ blue := (Finset.mem_sdiff.mp he).2
      have he_not_r : e ∉ red := fun h => he_not (Finset.mem_union_left _ h)
      have he_not_b : e ∉ blue := fun h => he_not (Finset.mem_union_right _ h)
      have hred'_sub : red ∪ {e} ⊆ boardEdges (n + 1) :=
        Finset.union_subset hred_sub (Finset.singleton_subset_iff.mpr he_board)
      have hdisj_mid : Disjoint (red ∪ {e}) blue :=
        Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr he_not_b⟩
      have hpos_orig : 0 < (boardEdges (n + 1) \ (red ∪ blue)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
      have hcard_mid : (boardEdges (n + 1) \ ((red ∪ {e}) ∪ blue)).card ≤ m := by
        rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he]; omega
      by_cases he_in : e ∈ innerEdges (succEmb v)
      · have he_not_B : e ∉ outerEdges (succEmb v) :=
          fun hB => (Finset.mem_sdiff.mp hB).2 he_in
        have hBr_eq : outerEdges (succEmb v) ∩ (red ∪ {e}) = outerEdges (succEmb v) ∩ red :=
          inter_union_singleton_of_notMem he_not_B
        obtain ⟨e₀, he₀_board, rfl⟩ := Finset.mem_map.mp he_in
        have he₀_free : e₀ ∈ boardEdges n \ (pull (succEmb v) blue ∪ pull (succEmb v) red) := by
          refine Finset.mem_sdiff.mpr ⟨he₀_board, ?_⟩
          simp only [Finset.mem_union, pull, Finset.mem_filter]
          rintro (⟨_, hb⟩ | ⟨_, hr⟩)
          · exact he_not_b hb
          · exact he_not_r hr
        have hfree_in_ne : boardEdges n \ (pull (succEmb v) blue ∪ pull (succEmb v) red) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨e₀, he₀_free⟩
        have hwin_true : WinFrom n true (pull (succEmb v) blue)
            (pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) := by
          rw [pull_union_inner (succEmb v) red he₀_board]
          exact (WinFrom_false_of_nonempty hfree_in_ne).mp hwin e₀ he₀_free
        by_cases hmid_empty : boardEdges (n + 1) \ ((red ∪ {embedEdge (succEmb v) e₀}) ∪ blue) = ∅
        · rw [WinFrom_of_empty hmid_empty] at hAwin'
          have hcov_mid : boardEdges (n + 1) ⊆ (red ∪ {embedEdge (succEmb v) e₀}) ∪ blue :=
            Finset.sdiff_eq_empty_iff_subset.mp hmid_empty
          have hcov_in : boardEdges n ⊆
              pull (succEmb v) blue ∪ pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀}) := by
            have := pull_cov (succEmb v) ((innerEdges_subset_boardEdges (succEmb v)).trans hcov_mid)
            rwa [Finset.union_comm] at this
          have hfree_in' : boardEdges n \
              (pull (succEmb v) blue ∪ pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) = ∅ :=
            Finset.sdiff_eq_empty_iff_subset.mpr hcov_in
          have hwin_false : WinFrom n false (pull (succEmb v) blue)
              (pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) := by
            rw [WinFrom_of_empty hfree_in']; exact (WinFrom_of_empty hfree_in').mp hwin_true
          exact bob_wins_succ_terminal hn v hmid_empty hdisj_mid hwin_false
            (by rw [hBr_eq]; exact hrv2) ((WinFrom_of_empty hmid_empty).mpr hAwin')
        · rw [WinFrom_false_of_nonempty hmid_empty] at hAwin'
          have hpos_mid :
              0 < (boardEdges (n + 1) \ ((red ∪ {embedEdge (succEmb v) e₀}) ∪ blue)).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmid_empty)
          by_cases hfree_in' : boardEdges n \
              (pull (succEmb v) blue ∪ pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) = ∅
          · have hwin_false0 : WinFrom n false (pull (succEmb v) blue)
                (pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) := by
              rw [WinFrom_of_empty hfree_in']; exact (WinFrom_of_empty hfree_in').mp hwin_true
            obtain ⟨f, hf_mid⟩ := Finset.nonempty_iff_ne_empty.mpr hmid_empty
            have hf_not_in : f ∉ innerEdges (succEmb v) := by
              intro hfin
              have : f ∈ innerEdges (succEmb v) \ ((red ∪ {embedEdge (succEmb v) e₀}) ∪ blue) :=
                Finset.mem_sdiff.mpr ⟨hfin, (Finset.mem_sdiff.mp hf_mid).2⟩
              rw [← map_sdiff_pull, hfree_in', Finset.map_empty] at this
              exact Finset.notMem_empty f this
            have hf_B : f ∈ outerEdges (succEmb v) :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf_mid).1, hf_not_in⟩
            have hf_not_rb : f ∉ (red ∪ {embedEdge (succEmb v) e₀}) ∪ blue :=
              (Finset.mem_sdiff.mp hf_mid).2
            have hf_not_b : f ∉ blue := fun h => hf_not_rb (Finset.mem_union_right _ h)
            have hBb_eq :
                (outerEdges (succEmb v) ∩ (blue ∪ {f})).card =
                  (outerEdges (succEmb v) ∩ blue).card + 1 :=
              card_inter_union_singleton_of_mem hf_B hf_not_b
            have hcard2 :
                (boardEdges (n + 1) \
                  ((red ∪ {embedEdge (succEmb v) e₀}) ∪ (blue ∪ {f}))).card ≤ m := by
              rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
            have hblue'_sub : blue ∪ {f} ⊆ boardEdges (n + 1) :=
              Finset.union_subset hblue_sub
                (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hf_mid).1)
            have hdisj2 : Disjoint (red ∪ {embedEdge (succEmb v) e₀}) (blue ∪ {f}) :=
              Finset.disjoint_union_right.mpr ⟨hdisj_mid,
                Finset.disjoint_singleton_right.mpr (fun h => hf_not_rb (Finset.mem_union_left _ h))⟩
            have hwin_after : WinFrom n false (pull (succEmb v) (blue ∪ {f}))
                (pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) := by
              rw [pull_union_outer (succEmb v) blue hf_not_in]; exact hwin_false0
            have h1 :
                (outerEdges (succEmb v) ∩ red).card ≤ (outerEdges (succEmb v) ∩ blue).card + 1 :=
              hrv1 (Finset.nonempty_iff_ne_empty.mp ⟨f, Finset.mem_sdiff.mpr ⟨hf_B, fun h => by
                rcases Finset.mem_union.mp h with hr | hb
                · exact hf_not_rb (Finset.mem_union_left _ (Finset.mem_union_left _ hr))
                · exact hf_not_b hb⟩⟩)
            exact bob_wins_succ_from hn v m hcard2 hred'_sub hblue'_sub hdisj2 hwin_after
              (by rw [hBr_eq, hBb_eq]; omega) (fun _ => by rw [hBr_eq, hBb_eq]; omega)
              (hAwin' f hf_mid)
          · obtain ⟨f₀, hf₀_free, hwin_after0⟩ := (WinFrom_true_of_nonempty hfree_in').mp hwin_true
            have hf₀_board : f₀ ∈ boardEdges n := (Finset.mem_sdiff.mp hf₀_free).1
            have hf_in : embedEdge (succEmb v) f₀ ∈ innerEdges (succEmb v) :=
              Finset.mem_map.mpr ⟨f₀, hf₀_board, rfl⟩
            have hf_not_B : embedEdge (succEmb v) f₀ ∉ outerEdges (succEmb v) :=
              fun hB => (Finset.mem_sdiff.mp hB).2 hf_in
            have hf_mid : embedEdge (succEmb v) f₀ ∈
                boardEdges (n + 1) \ ((red ∪ {embedEdge (succEmb v) e₀}) ∪ blue) := by
              have : embedEdge (succEmb v) f₀ ∈
                  (boardEdges n \ (pull (succEmb v) blue ∪
                    pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀}))).map
                      (embedEdge (succEmb v)) :=
                Finset.mem_map.mpr ⟨f₀, hf₀_free, rfl⟩
              rw [map_sdiff_pull] at this
              exact Finset.mem_sdiff.mpr
                ⟨innerEdges_subset_boardEdges (succEmb v) (Finset.mem_sdiff.mp this).1,
                  (Finset.mem_sdiff.mp this).2⟩
            have hBb_eq :
                outerEdges (succEmb v) ∩ (blue ∪ {embedEdge (succEmb v) f₀}) =
                  outerEdges (succEmb v) ∩ blue :=
              inter_union_singleton_of_notMem hf_not_B
            have hcard2 :
                (boardEdges (n + 1) \
                  ((red ∪ {embedEdge (succEmb v) e₀}) ∪
                    (blue ∪ {embedEdge (succEmb v) f₀}))).card ≤ m := by
              rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
            have hblue'_sub : blue ∪ {embedEdge (succEmb v) f₀} ⊆ boardEdges (n + 1) :=
              Finset.union_subset hblue_sub
                (Finset.singleton_subset_iff.mpr (embedEdge_mem_boardEdges (succEmb v) hf₀_board))
            have hdisj2 :
                Disjoint (red ∪ {embedEdge (succEmb v) e₀}) (blue ∪ {embedEdge (succEmb v) f₀}) :=
              Finset.disjoint_union_right.mpr ⟨hdisj_mid,
                Finset.disjoint_singleton_right.mpr
                  (fun h => (Finset.mem_sdiff.mp hf_mid).2 (Finset.mem_union_left _ h))⟩
            have hwin_after :
                WinFrom n false (pull (succEmb v) (blue ∪ {embedEdge (succEmb v) f₀}))
                  (pull (succEmb v) (red ∪ {embedEdge (succEmb v) e₀})) := by
              rw [pull_union_inner (succEmb v) blue hf₀_board]; exact hwin_after0
            have hBsdiff_sub :
                outerEdges (succEmb v) \
                  ((red ∪ {embedEdge (succEmb v) e₀}) ∪ (blue ∪ {embedEdge (succEmb v) f₀})) ⊆
                outerEdges (succEmb v) \ (red ∪ blue) := by
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
              exact ⟨hx.1, fun h => hx.2 (h.elim (fun hr => Or.inl (Or.inl hr))
                (fun hb => Or.inr (Or.inl hb)))⟩
            exact bob_wins_succ_from hn v m hcard2 hred'_sub hblue'_sub hdisj2 hwin_after
              (by rw [hBr_eq, hBb_eq]; exact hrv2)
              (fun hBne => by
                rw [hBr_eq, hBb_eq]
                exact hrv1 (fun h0 => hBne (Finset.subset_empty.mp (h0 ▸ hBsdiff_sub))))
              (hAwin' (embedEdge (succEmb v) f₀) hf_mid)
      · have he_B : e ∈ outerEdges (succEmb v) := Finset.mem_sdiff.mpr ⟨he_board, he_in⟩
        have h1 :
            (outerEdges (succEmb v) ∩ red).card ≤ (outerEdges (succEmb v) ∩ blue).card + 1 :=
          hrv1 (Finset.nonempty_iff_ne_empty.mp ⟨e, Finset.mem_sdiff.mpr ⟨he_B, he_not⟩⟩)
        have hBr_card :
            (outerEdges (succEmb v) ∩ (red ∪ {e})).card =
              (outerEdges (succEmb v) ∩ red).card + 1 :=
          card_inter_union_singleton_of_mem he_B he_not_r
        have hwin_mid : WinFrom n false (pull (succEmb v) blue) (pull (succEmb v) (red ∪ {e})) := by
          rw [pull_union_outer (succEmb v) red he_in]; exact hwin
        by_cases hmid_empty : boardEdges (n + 1) \ ((red ∪ {e}) ∪ blue) = ∅
        · rw [WinFrom_of_empty hmid_empty] at hAwin'
          exact bob_wins_succ_terminal hn v hmid_empty hdisj_mid hwin_mid
            (by rw [hBr_card]; omega) ((WinFrom_of_empty hmid_empty).mpr hAwin')
        · rw [WinFrom_false_of_nonempty hmid_empty] at hAwin'
          have hpos_mid : 0 < (boardEdges (n + 1) \ ((red ∪ {e}) ∪ blue)).card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hmid_empty)
          by_cases hB_mid : outerEdges (succEmb v) \ ((red ∪ {e}) ∪ blue) = ∅
          · obtain ⟨f, hf_mid⟩ := Finset.nonempty_iff_ne_empty.mpr hmid_empty
            have hf_in : f ∈ innerEdges (succEmb v) := by
              by_contra hnot_in
              have : f ∈ outerEdges (succEmb v) \ ((red ∪ {e}) ∪ blue) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf_mid).1, hnot_in⟩,
                  (Finset.mem_sdiff.mp hf_mid).2⟩
              rw [hB_mid] at this
              exact Finset.notMem_empty f this
            have hf_not_B : f ∉ outerEdges (succEmb v) :=
              fun hB => (Finset.mem_sdiff.mp hB).2 hf_in
            obtain ⟨f₀, hf₀_board, rfl⟩ := Finset.mem_map.mp hf_in
            have hBb_eq :
                outerEdges (succEmb v) ∩ (blue ∪ {embedEdge (succEmb v) f₀}) =
                  outerEdges (succEmb v) ∩ blue :=
              inter_union_singleton_of_notMem hf_not_B
            have hwin_after :
                WinFrom n false (pull (succEmb v) (blue ∪ {embedEdge (succEmb v) f₀}))
                  (pull (succEmb v) (red ∪ {e})) := by
              rw [pull_union_inner (succEmb v) blue hf₀_board]
              exact WinFrom_mono Finset.subset_union_left (Finset.Subset.refl _) hwin_mid
            have hcard2 :
                (boardEdges (n + 1) \
                  ((red ∪ {e}) ∪ (blue ∪ {embedEdge (succEmb v) f₀}))).card ≤ m := by
              rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
            have hblue'_sub : blue ∪ {embedEdge (succEmb v) f₀} ⊆ boardEdges (n + 1) :=
              Finset.union_subset hblue_sub
                (Finset.singleton_subset_iff.mpr (embedEdge_mem_boardEdges (succEmb v) hf₀_board))
            have hdisj2 : Disjoint (red ∪ {e}) (blue ∪ {embedEdge (succEmb v) f₀}) :=
              Finset.disjoint_union_right.mpr ⟨hdisj_mid,
                Finset.disjoint_singleton_right.mpr
                  (fun h => (Finset.mem_sdiff.mp hf_mid).2 (Finset.mem_union_left _ h))⟩
            have hB_after_empty :
                outerEdges (succEmb v) \
                  ((red ∪ {e}) ∪ (blue ∪ {embedEdge (succEmb v) f₀})) = ∅ := by
              apply Finset.subset_empty.mp
              rw [← hB_mid]
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
              exact ⟨hx.1, fun h => hx.2 (h.elim Or.inl (fun hb => Or.inr (Or.inl hb)))⟩
            exact bob_wins_succ_from hn v m hcard2 hred'_sub hblue'_sub hdisj2 hwin_after
              (by rw [hBr_card, hBb_eq]; omega) (fun hBne => (hBne hB_after_empty).elim)
              (hAwin' (embedEdge (succEmb v) f₀) hf_mid)
          · obtain ⟨f, hf_Bfree⟩ := Finset.nonempty_iff_ne_empty.mpr hB_mid
            have hf_B : f ∈ outerEdges (succEmb v) := (Finset.mem_sdiff.mp hf_Bfree).1
            have hf_not_in : f ∉ innerEdges (succEmb v) := (Finset.mem_sdiff.mp hf_B).2
            have hf_not_rb : f ∉ (red ∪ {e}) ∪ blue := (Finset.mem_sdiff.mp hf_Bfree).2
            have hf_mid : f ∈ boardEdges (n + 1) \ ((red ∪ {e}) ∪ blue) :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hf_B).1, hf_not_rb⟩
            have hf_not_b : f ∉ blue := fun h => hf_not_rb (Finset.mem_union_right _ h)
            have hBb_card :
                (outerEdges (succEmb v) ∩ (blue ∪ {f})).card =
                  (outerEdges (succEmb v) ∩ blue).card + 1 :=
              card_inter_union_singleton_of_mem hf_B hf_not_b
            have hwin_after :
                WinFrom n false (pull (succEmb v) (blue ∪ {f}))
                  (pull (succEmb v) (red ∪ {e})) := by
              rw [pull_union_outer (succEmb v) blue hf_not_in]; exact hwin_mid
            have hcard2 : (boardEdges (n + 1) \ ((red ∪ {e}) ∪ (blue ∪ {f}))).card ≤ m := by
              rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
            have hblue'_sub : blue ∪ {f} ⊆ boardEdges (n + 1) :=
              Finset.union_subset hblue_sub
                (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hf_B).1)
            have hdisj2 : Disjoint (red ∪ {e}) (blue ∪ {f}) :=
              Finset.disjoint_union_right.mpr ⟨hdisj_mid,
                Finset.disjoint_singleton_right.mpr (fun h => hf_not_rb (Finset.mem_union_left _ h))⟩
            exact bob_wins_succ_from hn v m hcard2 hred'_sub hblue'_sub hdisj2 hwin_after
              (by rw [hBr_card, hBb_card]; omega) (fun _ => by rw [hBr_card, hBb_card]; omega)
              (hAwin' f hf_mid)

/-- Proposition 9 of Malekshahian–Spiro (`arXiv:2410.18304`):
If Alice wins `Star(n)` for `n ≥ 3`, then Bob wins `Star(n + 1)`. -/
theorem not_aliceWinsStar_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) := by
  rw [AliceWinsStar_iff_WinFrom]
  intro hA
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have he_init_mem : s((⟨0, by omega⟩ : Fin (n + 1)), ⟨1, by omega⟩) ∈ boardEdges (n + 1) :=
    mk_mem_boardEdges_iff.mpr h01
  have hfree0 : boardEdges (n + 1) \ (∅ ∪ ∅) ≠ ∅ := by
    simp only [Finset.union_idempotent, Finset.sdiff_empty]
    exact Finset.nonempty_iff_ne_empty.mp ⟨_, he_init_mem⟩
  rw [WinFrom_true_of_nonempty hfree0] at hA
  obtain ⟨e₁, he₁, hA1⟩ := hA
  simp only [Finset.union_idempotent, Finset.sdiff_empty, Finset.empty_union] at he₁ hA1
  induction e₁ using Sym2.ind with
  | _ u v =>
    have he₁_not_in : s(u, v) ∉ innerEdges (succEmb v) := (notMem_innerEdges_succAbove v u).1
    have he₁_B : s(u, v) ∈ outerEdges (succEmb v) := Finset.mem_sdiff.mpr ⟨he₁, he₁_not_in⟩
    let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
    have h01n : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have he₀ : e₀ ∈ boardEdges n := mk_mem_boardEdges_iff.mpr h01n
    have hf₁_in : embedEdge (succEmb v) e₀ ∈ innerEdges (succEmb v) :=
      Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
    have hf₁_not_B : embedEdge (succEmb v) e₀ ∉ outerEdges (succEmb v) :=
      fun hB => (Finset.mem_sdiff.mp hB).2 hf₁_in
    have hf₁_board : embedEdge (succEmb v) e₀ ∈ boardEdges (n + 1) :=
      embedEdge_mem_boardEdges (succEmb v) he₀
    have hf₁_ne_e₁ : embedEdge (succEmb v) e₀ ≠ s(u, v) :=
      fun heq => he₁_not_in (heq ▸ hf₁_in)
    have hf₁_free : embedEdge (succEmb v) e₀ ∈ boardEdges (n + 1) \ ({s(u, v)} ∪ ∅) :=
      Finset.mem_sdiff.mpr ⟨hf₁_board, by
        simp only [Finset.union_empty, Finset.mem_singleton]
        exact hf₁_ne_e₁⟩
    have hfree1 : boardEdges (n + 1) \ ({s(u, v)} ∪ ∅) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨_, hf₁_free⟩
    rw [WinFrom_false_of_nonempty hfree1] at hA1
    have hA2 := hA1 (embedEdge (succEmb v) e₀) hf₁_free
    simp only [Finset.empty_union] at hA2
    have hwin_init :
        WinFrom n false (pull (succEmb v) {embedEdge (succEmb v) e₀})
          (pull (succEmb v) {s(u, v)}) := by
      have hp1 :
          pull (succEmb v) ({embedEdge (succEmb v) e₀} : Finset (Sym2 (Fin (n + 1)))) = {e₀} := by
        simpa [pull_empty] using pull_union_inner (succEmb v) ∅ he₀
      have hp2 :
          pull (succEmb v) ({s(u, v)} : Finset (Sym2 (Fin (n + 1)))) = ∅ := by
        simpa [pull_empty] using pull_union_outer (succEmb v) ∅ he₁_not_in
      rw [hp1, hp2]
      exact WinFrom_first_any h he₀
    have hBr : (outerEdges (succEmb v) ∩ {s(u, v)}).card = 1 := by
      rw [Finset.inter_singleton_of_mem he₁_B, Finset.card_singleton]
    have hBb : (outerEdges (succEmb v) ∩ {embedEdge (succEmb v) e₀}).card = 0 := by
      rw [Finset.inter_singleton_of_notMem hf₁_not_B, Finset.card_empty]
    exact bob_wins_succ_from hn v _ le_rfl
      (Finset.singleton_subset_iff.mpr he₁)
      (Finset.singleton_subset_iff.mpr hf₁_board)
      (Finset.disjoint_singleton.mpr hf₁_ne_e₁.symm)
      hwin_init
      (by simp only [hBr, hBb]; omega)
      (fun _ => by simp only [hBr, hBb]; omega)
      hA2

end Prop9

/-! ## Section 5: Proposition 10 (`AliceWinsStar n → ¬ AliceWinsStar (n + 2)` for `3 ≤ n`) -/

section Prop10

open scoped Classical

lemma card_erase_two_fin {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) :
    ((Finset.univ.erase v₁).erase v₂).card = n := by
  have hv₂ : v₂ ∈ (Finset.univ : Finset (Fin (n + 2))).erase v₁ :=
    Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hv₂, Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_fin]
  omega

/-- Canonical embedding `Fin n ↪ Fin (n + 2)` whose image is `{v₁, v₂}ᶜ`. -/
noncomputable def pairOutEmb {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) :
    Fin n ↪ Fin (n + 2) :=
  (((Finset.univ.erase v₁).erase v₂).orderEmbOfFin (card_erase_two_fin h12)).toEmbedding

lemma pairOutEmb_mem_sdiff {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x : Fin n) :
    pairOutEmb h12 x ∈ (Finset.univ.erase v₁).erase v₂ :=
  Finset.orderEmbOfFin_mem ((Finset.univ.erase v₁).erase v₂) (card_erase_two_fin h12) x

lemma pairOutEmb_ne_left {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x : Fin n) :
    pairOutEmb h12 x ≠ v₁ :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp (pairOutEmb_mem_sdiff h12 x)).2).1

lemma pairOutEmb_ne_right {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x : Fin n) :
    pairOutEmb h12 x ≠ v₂ :=
  (Finset.mem_erase.mp (pairOutEmb_mem_sdiff h12 x)).1

lemma exists_pairOutEmb_eq {n : ℕ} {v₁ v₂ w : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    (hw₁ : w ≠ v₁) (hw₂ : w ≠ v₂) :
    ∃ x : Fin n, pairOutEmb h12 x = w := by
  have hw_mem : w ∈ (((Finset.univ.erase v₁).erase v₂) : Set (Fin (n + 2))) := by
    simp [hw₁, hw₂]
  rw [← Finset.range_orderEmbOfFin ((Finset.univ.erase v₁).erase v₂) (card_erase_two_fin h12)]
    at hw_mem
  exact hw_mem

lemma outsider_filter_pairOutEmb {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) :
    Finset.univ.filter (fun w : Fin (n + 2) => ∀ y : Fin n, pairOutEmb h12 y ≠ w) = {v₁, v₂} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · intro hw
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hx⟩ := exists_pairOutEmb_eq h12 hnot.1 hnot.2
    exact hw x hx
  · rintro (rfl | rfl) y
    · exact pairOutEmb_ne_left h12 y
    · exact pairOutEmb_ne_right h12 y

lemma notMem_innerEdges_of_left {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (w : Fin (n + 2)) :
    s(v₁, w) ∉ innerEdges (pairOutEmb h12) ∧ s(w, v₁) ∉ innerEdges (pairOutEmb h12) := by
  have h1 : s(v₁, w) ∉ innerEdges (pairOutEmb h12) := by
    intro hmem
    obtain ⟨e₀, _, heq⟩ := Finset.mem_map.mp hmem
    induction e₀ using Sym2.ind with
    | _ p q =>
      rw [embedEdge_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact pairOutEmb_ne_left h12 p hp
      · exact pairOutEmb_ne_left h12 q hq
  exact ⟨h1, by rwa [Sym2.eq_swap]⟩

lemma notMem_innerEdges_of_right {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (w : Fin (n + 2)) :
    s(v₂, w) ∉ innerEdges (pairOutEmb h12) ∧ s(w, v₂) ∉ innerEdges (pairOutEmb h12) := by
  have h1 : s(v₂, w) ∉ innerEdges (pairOutEmb h12) := by
    intro hmem
    obtain ⟨e₀, _, heq⟩ := Finset.mem_map.mp hmem
    induction e₀ using Sym2.ind with
    | _ p q =>
      rw [embedEdge_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨hp, _⟩ | ⟨_, hq⟩
      · exact pairOutEmb_ne_right h12 p hp
      · exact pairOutEmb_ne_right h12 q hq
  exact ⟨h1, by rwa [Sym2.eq_swap]⟩

lemma mem_outerEdges_pairOutEmb_cases {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {e : Sym2 (Fin (n + 2))} (he : e ∈ outerEdges (pairOutEmb h12)) :
    e = s(v₁, v₂) ∨ (∃ x : Fin n, e = s(v₁, pairOutEmb h12 x)) ∨
      (∃ x : Fin n, e = s(v₂, pairOutEmb h12 x)) := by
  obtain ⟨he_board, hnot_in⟩ := Finset.mem_sdiff.mp he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mk_mem_boardEdges_iff.mp he_board
    by_cases ha1 : a = v₁
    · subst ha1
      by_cases hb2 : b = v₂
      · subst hb2; exact Or.inl rfl
      · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hab.symm hb2
        exact Or.inr (Or.inl ⟨x, rfl⟩)
    · by_cases hb1 : b = v₁
      · subst hb1
        by_cases ha2 : a = v₂
        · subst ha2; exact Or.inl Sym2.eq_swap
        · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 ha1 ha2
          exact Or.inr (Or.inl ⟨x, Sym2.eq_swap⟩)
      · by_cases ha2 : a = v₂
        · subst ha2
          obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hb1 hab.symm
          exact Or.inr (Or.inr ⟨x, rfl⟩)
        · by_cases hb2 : b = v₂
          · subst hb2
            obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 ha1 ha2
            exact Or.inr (Or.inr ⟨x, Sym2.eq_swap⟩)
          · exfalso
            obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 ha1 ha2
            obtain ⟨y, rfl⟩ := exists_pairOutEmb_eq h12 hb1 hb2
            have hxy : x ≠ y := fun h => hab (congrArg (pairOutEmb h12) h)
            exact hnot_in (Finset.mem_map.mpr ⟨s(x, y), mk_mem_boardEdges_iff.mpr hxy, rfl⟩)

lemma cross_edge_left_inj {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) {x y : Fin n} :
    s(v₁, pairOutEmb h12 x) = s(v₁, pairOutEmb h12 y) ↔ x = y := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact (pairOutEmb h12).injective h
    · exact (pairOutEmb_ne_left h12 y h.symm).elim
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

lemma cross_edge_right_inj {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) {x y : Fin n} :
    s(v₂, pairOutEmb h12 x) = s(v₂, pairOutEmb h12 y) ↔ x = y := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact (pairOutEmb h12).injective h
    · exact (pairOutEmb_ne_right h12 y h.symm).elim
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

lemma cross_edge_left_ne_right {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x y : Fin n) :
    s(v₁, pairOutEmb h12 x) ≠ s(v₂, pairOutEmb h12 y) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h12 h
  · exact pairOutEmb_ne_left h12 y h.symm

lemma cross_edge_left_ne_pair {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x : Fin n) :
    s(v₁, pairOutEmb h12 x) ≠ s(v₁, v₂) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact pairOutEmb_ne_right h12 x h
  · exact h12 h

lemma cross_edge_right_ne_pair {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂) (x : Fin n) :
    s(v₂, pairOutEmb h12 x) ≠ s(v₁, v₂) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · exact h12.symm h
  · exact pairOutEmb_ne_left h12 x h

lemma degree_v1_eq {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    (E : Finset (Sym2 (Fin (n + 2)))) :
    (graphOf E).degree v₁ =
      (if s(v₁, v₂) ∈ E then 1 else 0) +
      (Finset.univ.filter (fun x : Fin n => s(v₁, pairOutEmb h12 x) ∈ E)).card := by
  rw [degree_graphOf_eq]
  let S₁ := ({v₂} : Finset (Fin (n + 2))).filter (fun w => s(v₁, w) ∈ E ∧ v₁ ≠ w)
  let S₂ := (Finset.univ.filter (fun x : Fin n => s(v₁, pairOutEmb h12 x) ∈ E)).map
    (pairOutEmb h12)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwv2 : w = v₂ := Finset.mem_singleton.mp (Finset.mem_filter.mp hw1).1
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw2
    exact pairOutEmb_ne_right h12 x hwv2
  have heq : Finset.univ.filter (fun w : Fin (n + 2) => s(v₁, w) ∈ E ∧ v₁ ≠ w) = S₁ ∪ S₂ := by
    ext w
    rw [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨_, hE, hne⟩
      by_cases hw2 : w = v₂
      · subst hw2
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hE, h12⟩)
      · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hne.symm hw2
        exact Or.inr (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩)
    · rintro (h1 | h2)
      · obtain ⟨_, hE, hne⟩ := Finset.mem_filter.mp h1
        exact ⟨Finset.mem_univ _, hE, hne⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h2
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (pairOutEmb_ne_left h12 x).symm⟩
  have hcard1 : S₁.card = if s(v₁, v₂) ∈ E then 1 else 0 := by
    by_cases hE : s(v₁, v₂) ∈ E
    · have : S₁ = {v₂} := by
        ext w
        simp only [S₁, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hE, h ▸ h12⟩⟩
      simp [this, hE]
    · have : S₁ = ∅ := by
        ext w
        simp only [S₁, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h, _⟩
        exact hE h
      simp [this, hE]
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard1, Finset.card_map]

lemma degree_v2_eq {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    (E : Finset (Sym2 (Fin (n + 2)))) :
    (graphOf E).degree v₂ =
      (if s(v₁, v₂) ∈ E then 1 else 0) +
      (Finset.univ.filter (fun x : Fin n => s(v₂, pairOutEmb h12 x) ∈ E)).card := by
  rw [degree_graphOf_eq]
  let S₁ := ({v₁} : Finset (Fin (n + 2))).filter (fun w => s(v₂, w) ∈ E ∧ v₂ ≠ w)
  let S₂ := (Finset.univ.filter (fun x : Fin n => s(v₂, pairOutEmb h12 x) ∈ E)).map
    (pairOutEmb h12)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwv1 : w = v₁ := Finset.mem_singleton.mp (Finset.mem_filter.mp hw1).1
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw2
    exact pairOutEmb_ne_left h12 x hwv1
  have heq : Finset.univ.filter (fun w : Fin (n + 2) => s(v₂, w) ∈ E ∧ v₂ ≠ w) = S₁ ∪ S₂ := by
    ext w
    rw [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨_, hE, hne⟩
      by_cases hw1 : w = v₁
      · subst hw1
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hE, h12.symm⟩)
      · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hw1 hne.symm
        exact Or.inr (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩, rfl⟩)
    · rintro (h1 | h2)
      · obtain ⟨_, hE, hne⟩ := Finset.mem_filter.mp h1
        exact ⟨Finset.mem_univ _, hE, hne⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h2
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, (pairOutEmb_ne_right h12 x).symm⟩
  have hcard1 : S₁.card = if s(v₁, v₂) ∈ E then 1 else 0 := by
    have hswap : s(v₂, v₁) ∈ E ↔ s(v₁, v₂) ∈ E := by rw [Sym2.eq_swap]
    by_cases hE : s(v₁, v₂) ∈ E
    · have : S₁ = {v₁} := by
        ext w
        simp only [S₁, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hswap.mpr hE, h ▸ h12.symm⟩⟩
      simp [this, hE]
    · have : S₁ = ∅ := by
        ext w
        simp only [S₁, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h, _⟩
        exact hE (hswap.mp h)
      simp [this, hE]
  rw [heq, Finset.card_union_of_disjoint hdisj, hcard1, Finset.card_map]

/-- Shared inner-vertex terminal degree comparison for `Star(n + 2)` (both $S_3$ and $S_4$). -/
lemma inner_degrees_le_maxDegree_blue {n : ℕ} (hn : 3 ≤ n) {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {red blue : Finset (Sym2 (Fin (n + 2)))}
    (hcov : boardEdges (n + 2) ⊆ red ∪ blue)
    (hdisj : Disjoint red blue)
    (hwin : starWin n (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) red))
    (y : Fin n)
    (hy_blue : ∀ x : Fin n, x ≠ y →
      s(v₁, pairOutEmb h12 x) ∈ blue ∨ s(v₂, pairOutEmb h12 x) ∈ blue) :
    ∀ x : Fin n, (graphOf red).degree (pairOutEmb h12 x) ≤ (graphOf blue).maxDegree := by
  have hW := outsider_filter_pairOutEmb h12
  have hcardW : ({v₁, v₂} : Finset (Fin (n + 2))).card = 2 := Finset.card_pair h12
  have hdeg_r_all : ∀ x : Fin n,
      (graphOf red).degree (pairOutEmb h12 x) ≤
        (graphOf (pull (pairOutEmb h12) red)).degree x + 2 := by
    intro x
    have hx := degree_embed_eq (pairOutEmb h12) red x
    dsimp only at hx
    rw [hW] at hx
    have hle : (({v₁, v₂} : Finset (Fin (n + 2))).filter
        (fun w => s(pairOutEmb h12 x, w) ∈ red)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by rw [hcardW])
    omega
  have hdeg_ne_y : ∀ x : Fin n, x ≠ y →
      (graphOf red).degree (pairOutEmb h12 x) ≤
        (graphOf (pull (pairOutEmb h12) red)).degree x + 1 ∧
      (graphOf (pull (pairOutEmb h12) blue)).degree x + 1 ≤
        (graphOf blue).degree (pairOutEmb h12 x) := by
    intro x hxy
    have hxr := degree_embed_eq (pairOutEmb h12) red x
    have hxb := degree_embed_eq (pairOutEmb h12) blue x
    dsimp only at hxr hxb
    rw [hW] at hxr hxb
    rcases hy_blue x hxy with hb1 | hb2
    · have hb1' : s(pairOutEmb h12 x, v₁) ∈ blue := by rwa [Sym2.eq_swap]
      have hr1' : s(pairOutEmb h12 x, v₁) ∉ red := Finset.disjoint_right.mp hdisj hb1'
      have hfb : 1 ≤ (({v₁, v₂} : Finset (Fin (n + 2))).filter
          (fun w => s(pairOutEmb h12 x, w) ∈ blue)).card :=
        Finset.one_le_card.mpr ⟨v₁, Finset.mem_filter.mpr ⟨by simp, hb1'⟩⟩
      have hfr : (({v₁, v₂} : Finset (Fin (n + 2))).filter
          (fun w => s(pairOutEmb h12 x, w) ∈ red)).card ≤ 1 := by
        have hsub : ({v₁, v₂} : Finset (Fin (n + 2))).filter
            (fun w => s(pairOutEmb h12 x, w) ∈ red) ⊆ {v₂} := by
          intro w hw
          obtain ⟨hw12, hwr⟩ := Finset.mem_filter.mp hw
          rcases Finset.mem_insert.mp hw12 with rfl | hw2
          · exact (hr1' hwr).elim
          · exact hw2
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
    · have hb2' : s(pairOutEmb h12 x, v₂) ∈ blue := by rwa [Sym2.eq_swap]
      have hr2' : s(pairOutEmb h12 x, v₂) ∉ red := Finset.disjoint_right.mp hdisj hb2'
      have hfb : 1 ≤ (({v₁, v₂} : Finset (Fin (n + 2))).filter
          (fun w => s(pairOutEmb h12 x, w) ∈ blue)).card :=
        Finset.one_le_card.mpr ⟨v₂, Finset.mem_filter.mpr ⟨by simp, hb2'⟩⟩
      have hfr : (({v₁, v₂} : Finset (Fin (n + 2))).filter
          (fun w => s(pairOutEmb h12 x, w) ∈ red)).card ≤ 1 := by
        have hsub : ({v₁, v₂} : Finset (Fin (n + 2))).filter
            (fun w => s(pairOutEmb h12 x, w) ∈ red) ⊆ {v₁} := by
          intro w hw
          obtain ⟨hw12, hwr⟩ := Finset.mem_filter.mp hw
          rcases Finset.mem_insert.mp hw12 with rfl | hw2
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hw2] at hwr
            exact (hr2' hwr).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, hz⟩ := (graphOf (pull (pairOutEmb h12) blue)).exists_maximal_degree_vertex
  have hgt_in :
      (graphOf (pull (pairOutEmb h12) red)).maxDegree <
        (graphOf (pull (pairOutEmb h12) blue)).degree z := by
    rw [← hz]; exact hwin
  intro x
  have hxr_in :
      (graphOf (pull (pairOutEmb h12) red)).degree x ≤
        (graphOf (pull (pairOutEmb h12) red)).maxDegree :=
    (graphOf (pull (pairOutEmb h12) red)).degree_le_maxDegree x
  by_cases hzy : z ≠ y
  · have hzb := (hdeg_ne_y z hzy).2
    have hz_le : (graphOf blue).degree (pairOutEmb h12 z) ≤ (graphOf blue).maxDegree :=
      (graphOf blue).degree_le_maxDegree (pairOutEmb h12 z)
    have hxr_tot := hdeg_r_all x
    omega
  · push Not at hzy
    subst hzy
    by_cases hgap2 :
        (graphOf (pull (pairOutEmb h12) red)).degree z + 2 ≤
          (graphOf (pull (pairOutEmb h12) blue)).degree z
    · have hzb0 : (graphOf (pull (pairOutEmb h12) blue)).degree z ≤
          (graphOf blue).degree (pairOutEmb h12 z) := by
        have := degree_embed_eq (pairOutEmb h12) blue z
        dsimp only at this; omega
      have hz_le : (graphOf blue).degree (pairOutEmb h12 z) ≤ (graphOf blue).maxDegree :=
        (graphOf blue).degree_le_maxDegree (pairOutEmb h12 z)
      by_cases hxz : x = z
      · subst hxz
        have hzr_tot := hdeg_r_all x
        omega
      · have hxr1 := (hdeg_ne_y x hxz).1
        omega
    · -- Tight case: `deg'_B(z) = deg'_R(z) + 1 = maxDegree_R + 1`. Pick any `u ≠ z`!
      have hex_u : ∃ u : Fin n, u ≠ z := by
        by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ z
        · exact ⟨⟨0, by omega⟩, h0⟩
        · push Not at h0
          refine ⟨⟨1, by omega⟩, ?_⟩
          rw [← h0]; simp [Fin.ext_iff]
      obtain ⟨u, huz⟩ := hex_u
      have hcov_in : boardEdges n ⊆ pull (pairOutEmb h12) blue ∪ pull (pairOutEmb h12) red := by
        have := pull_cov (pairOutEmb h12)
          ((innerEdges_subset_boardEdges (pairOutEmb h12)).trans hcov)
        rwa [Finset.union_comm] at this
      have hdisj_in : Disjoint (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) red) :=
        pull_disjoint (pairOutEmb h12) hdisj.symm
      have hsumz := degree_add_degree_eq_pred hcov_in hdisj_in z
      have hsumu := degree_add_degree_eq_pred hcov_in hdisj_in u
      have hzr_in : (graphOf (pull (pairOutEmb h12) red)).degree z ≤
          (graphOf (pull (pairOutEmb h12) red)).maxDegree :=
        (graphOf (pull (pairOutEmb h12) red)).degree_le_maxDegree z
      have hur_in : (graphOf (pull (pairOutEmb h12) red)).degree u ≤
          (graphOf (pull (pairOutEmb h12) red)).maxDegree :=
        (graphOf (pull (pairOutEmb h12) red)).degree_le_maxDegree u
      have hub1 := (hdeg_ne_y u huz).2
      have hu_le : (graphOf blue).degree (pairOutEmb h12 u) ≤ (graphOf blue).maxDegree :=
        (graphOf blue).degree_le_maxDegree (pairOutEmb h12 u)
      have hxr_tot := hdeg_r_all x
      omega

/-- Master coupled involution-pairing game engine on $K_{n+2}$. -/
lemma bob_wins_paired_from {n : ℕ} {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    (P : Finset (Sym2 (Fin (n + 2)))) (hP_sub : P ⊆ outerEdges (pairOutEmb h12))
    (π : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)))
    (hπ_mem : ∀ e ∈ P, π e ∈ P)
    (hπ_ne : ∀ e ∈ P, π e ≠ e)
    (hπ_inv : ∀ e ∈ P, π (π e) = e)
    (red₀ blue₀ : Finset (Sym2 (Fin (n + 2))))
    (hterm : ∀ red blue,
      boardEdges (n + 2) ⊆ red ∪ blue →
      Disjoint red blue →
      red₀ ⊆ red →
      blue₀ ⊆ blue →
      starWin n (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) red) →
      (∀ e ∈ P, e ∈ red → π e ∈ blue) →
      (graphOf red).maxDegree ≤ (graphOf blue).maxDegree) :
    ∀ (m : ℕ) {red blue : Finset (Sym2 (Fin (n + 2)))},
      (boardEdges (n + 2) \ (red ∪ blue)).card ≤ m →
      red ⊆ boardEdges (n + 2) →
      blue ⊆ boardEdges (n + 2) →
      Disjoint red blue →
      red₀ ⊆ red →
      blue₀ ⊆ blue →
      outerEdges (pairOutEmb h12) \ P ⊆ red ∪ blue →
      WinFrom n false (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) red) →
      (∀ e ∈ P, e ∈ red → π e ∈ blue) →
      ¬ WinFrom (n + 2) true red blue
  | 0, red, blue, hm, _, _, hdisj, hr0, hb0, _, hwin, hpair => by
    intro hAwin
    have hfree : boardEdges (n + 2) \ (red ∪ blue) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [WinFrom_of_empty hfree] at hAwin
    have hcov : boardEdges (n + 2) ⊆ red ∪ blue := Finset.sdiff_eq_empty_iff_subset.mp hfree
    have hcov_in : boardEdges n ⊆ pull (pairOutEmb h12) blue ∪ pull (pairOutEmb h12) red := by
      have := pull_cov (pairOutEmb h12)
        ((innerEdges_subset_boardEdges (pairOutEmb h12)).trans hcov)
      rwa [Finset.union_comm] at this
    have hfree_in : boardEdges n \ (pull (pairOutEmb h12) blue ∪ pull (pairOutEmb h12) red) = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr hcov_in
    rw [WinFrom_of_empty hfree_in] at hwin
    exact Nat.not_lt.mpr (hterm red blue hcov hdisj hr0 hb0 hwin hpair) hAwin
  | m + 1, red, blue, hm, hred_sub, hblue_sub, hdisj, hr0, hb0, hout_cov, hwin, hpair => by
    intro hAwin
    by_cases hfree : boardEdges (n + 2) \ (red ∪ blue) = ∅
    · exact bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ hterm 0
        (by rw [hfree, Finset.card_empty]) hred_sub hblue_sub hdisj hr0 hb0 hout_cov hwin hpair
        hAwin
    · rw [WinFrom_true_of_nonempty hfree] at hAwin
      obtain ⟨e, he, hAwin'⟩ := hAwin
      have he_board : e ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp he).1
      have he_not : e ∉ red ∪ blue := (Finset.mem_sdiff.mp he).2
      have he_not_r : e ∉ red := fun h => he_not (Finset.mem_union_left _ h)
      have he_not_b : e ∉ blue := fun h => he_not (Finset.mem_union_right _ h)
      have hred'_sub : red ∪ {e} ⊆ boardEdges (n + 2) :=
        Finset.union_subset hred_sub (Finset.singleton_subset_iff.mpr he_board)
      have hdisj_mid : Disjoint (red ∪ {e}) blue :=
        Finset.disjoint_union_left.mpr ⟨hdisj, Finset.disjoint_singleton_left.mpr he_not_b⟩
      have hr0' : red₀ ⊆ red ∪ {e} := hr0.trans Finset.subset_union_left
      have hout_cov_mid : outerEdges (pairOutEmb h12) \ P ⊆ (red ∪ {e}) ∪ blue :=
        hout_cov.trans (Finset.union_subset_union_left Finset.subset_union_left)
      have hpos_orig : 0 < (boardEdges (n + 2) \ (red ∪ blue)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfree)
      have hcard_mid : (boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue)).card ≤ m := by
        rw [sdiff_union_left_singleton, Finset.card_erase_of_mem he]; omega
      -- Helper for finishing from mid-state `(red ∪ {e}, blue)` when `hpair_mid` ALREADY holds!
      have finish_already_paired :
          WinFrom n false (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) (red ∪ {e})) →
          (∀ x ∈ P, x ∈ red ∪ {e} → π x ∈ blue) →
          False := by
        intro hwin_m hpair_m
        by_cases hmid_empty : boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue) = ∅
        · rw [WinFrom_of_empty hmid_empty] at hAwin'
          exact bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ hterm 0
            (by rw [hmid_empty, Finset.card_empty]) hred'_sub hblue_sub hdisj_mid hr0' hb0
            hout_cov_mid hwin_m hpair_m ((WinFrom_of_empty hmid_empty).mpr hAwin')
        · rw [WinFrom_false_of_nonempty hmid_empty] at hAwin'
          obtain ⟨f, hf_mid⟩ := Finset.nonempty_iff_ne_empty.mpr hmid_empty
          have hpos_mid : 0 < (boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue)).card :=
            Finset.card_pos.mpr ⟨f, hf_mid⟩
          have hcard2 : (boardEdges (n + 2) \ ((red ∪ {e}) ∪ (blue ∪ {f}))).card ≤ m := by
            rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
          have hblue'_sub : blue ∪ {f} ⊆ boardEdges (n + 2) :=
            Finset.union_subset hblue_sub
              (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hf_mid).1)
          have hdisj2 : Disjoint (red ∪ {e}) (blue ∪ {f}) :=
            Finset.disjoint_union_right.mpr ⟨hdisj_mid,
              Finset.disjoint_singleton_right.mpr
                (fun h => (Finset.mem_sdiff.mp hf_mid).2 (Finset.mem_union_left _ h))⟩
          have hwin_after :
              WinFrom n false (pull (pairOutEmb h12) (blue ∪ {f}))
                (pull (pairOutEmb h12) (red ∪ {e})) := by
            by_cases hfin : f ∈ innerEdges (pairOutEmb h12)
            · obtain ⟨f₀, hf₀_board, rfl⟩ := Finset.mem_map.mp hfin
              rw [pull_union_inner (pairOutEmb h12) blue hf₀_board]
              exact WinFrom_mono Finset.subset_union_left (Finset.Subset.refl _) hwin_m
            · rw [pull_union_outer (pairOutEmb h12) blue hfin]; exact hwin_m
          exact bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ hterm m
            hcard2 hred'_sub hblue'_sub hdisj2 hr0' (hb0.trans Finset.subset_union_left)
            (hout_cov_mid.trans (Finset.union_subset_union_right Finset.subset_union_left))
            hwin_after (fun x hxP hxr => Finset.mem_union_left _ (hpair_m x hxP hxr))
            (hAwin' f hf_mid)
      by_cases he_in : e ∈ innerEdges (pairOutEmb h12)
      · have he_not_P : e ∉ P := fun hP => (Finset.mem_sdiff.mp (hP_sub hP)).2 he_in
        have hpair_mid : ∀ x ∈ P, x ∈ red ∪ {e} → π x ∈ blue := by
          intro x hxP hxr
          rcases Finset.mem_union.mp hxr with hxr' | hxe
          · exact hpair x hxP hxr'
          · exact (he_not_P ((Finset.mem_singleton.mp hxe) ▸ hxP)).elim
        obtain ⟨e₀, he₀_board, rfl⟩ := Finset.mem_map.mp he_in
        have he₀_free :
            e₀ ∈ boardEdges n \ (pull (pairOutEmb h12) blue ∪ pull (pairOutEmb h12) red) := by
          refine Finset.mem_sdiff.mpr ⟨he₀_board, ?_⟩
          simp only [Finset.mem_union, pull, Finset.mem_filter]
          rintro (⟨_, hb⟩ | ⟨_, hr⟩)
          · exact he_not_b hb
          · exact he_not_r hr
        have hfree_in_ne :
            boardEdges n \ (pull (pairOutEmb h12) blue ∪ pull (pairOutEmb h12) red) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨e₀, he₀_free⟩
        have hwin_true : WinFrom n true (pull (pairOutEmb h12) blue)
            (pull (pairOutEmb h12) (red ∪ {embedEdge (pairOutEmb h12) e₀})) := by
          rw [pull_union_inner (pairOutEmb h12) red he₀_board]
          exact (WinFrom_false_of_nonempty hfree_in_ne).mp hwin e₀ he₀_free
        by_cases hfree_in' : boardEdges n \
            (pull (pairOutEmb h12) blue ∪
              pull (pairOutEmb h12) (red ∪ {embedEdge (pairOutEmb h12) e₀})) = ∅
        · have hwin_false0 : WinFrom n false (pull (pairOutEmb h12) blue)
              (pull (pairOutEmb h12) (red ∪ {embedEdge (pairOutEmb h12) e₀})) := by
            rw [WinFrom_of_empty hfree_in']; exact (WinFrom_of_empty hfree_in').mp hwin_true
          exact finish_already_paired hwin_false0 hpair_mid
        · obtain ⟨f₀, hf₀_free, hwin_after0⟩ := (WinFrom_true_of_nonempty hfree_in').mp hwin_true
          have hf₀_board : f₀ ∈ boardEdges n := (Finset.mem_sdiff.mp hf₀_free).1
          have hf_mid : embedEdge (pairOutEmb h12) f₀ ∈
              boardEdges (n + 2) \ ((red ∪ {embedEdge (pairOutEmb h12) e₀}) ∪ blue) := by
            have : embedEdge (pairOutEmb h12) f₀ ∈
                (boardEdges n \ (pull (pairOutEmb h12) blue ∪
                  pull (pairOutEmb h12) (red ∪ {embedEdge (pairOutEmb h12) e₀}))).map
                    (embedEdge (pairOutEmb h12)) :=
              Finset.mem_map.mpr ⟨f₀, hf₀_free, rfl⟩
            rw [map_sdiff_pull] at this
            exact Finset.mem_sdiff.mpr
              ⟨innerEdges_subset_boardEdges (pairOutEmb h12) (Finset.mem_sdiff.mp this).1,
                (Finset.mem_sdiff.mp this).2⟩
          have hmid_ne :
              boardEdges (n + 2) \ ((red ∪ {embedEdge (pairOutEmb h12) e₀}) ∪ blue) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨_, hf_mid⟩
          rw [WinFrom_false_of_nonempty hmid_ne] at hAwin'
          have hpos_mid :
              0 < (boardEdges (n + 2) \ ((red ∪ {embedEdge (pairOutEmb h12) e₀}) ∪ blue)).card :=
            Finset.card_pos.mpr ⟨_, hf_mid⟩
          have hcard2 :
              (boardEdges (n + 2) \ ((red ∪ {embedEdge (pairOutEmb h12) e₀}) ∪
                (blue ∪ {embedEdge (pairOutEmb h12) f₀}))).card ≤ m := by
            rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hf_mid]; omega
          have hblue'_sub : blue ∪ {embedEdge (pairOutEmb h12) f₀} ⊆ boardEdges (n + 2) :=
            Finset.union_subset hblue_sub
              (Finset.singleton_subset_iff.mpr
                (embedEdge_mem_boardEdges (pairOutEmb h12) hf₀_board))
          have hdisj2 :
              Disjoint (red ∪ {embedEdge (pairOutEmb h12) e₀})
                (blue ∪ {embedEdge (pairOutEmb h12) f₀}) :=
            Finset.disjoint_union_right.mpr ⟨hdisj_mid,
              Finset.disjoint_singleton_right.mpr
                (fun h => (Finset.mem_sdiff.mp hf_mid).2 (Finset.mem_union_left _ h))⟩
          have hwin_after :
              WinFrom n false (pull (pairOutEmb h12) (blue ∪ {embedEdge (pairOutEmb h12) f₀}))
                (pull (pairOutEmb h12) (red ∪ {embedEdge (pairOutEmb h12) e₀})) := by
            rw [pull_union_inner (pairOutEmb h12) blue hf₀_board]; exact hwin_after0
          exact bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ hterm m
            hcard2 hred'_sub hblue'_sub hdisj2 hr0' (hb0.trans Finset.subset_union_left)
            (hout_cov_mid.trans (Finset.union_subset_union_right Finset.subset_union_left))
            hwin_after (fun x hxP hxr => Finset.mem_union_left _ (hpair_mid x hxP hxr))
            (hAwin' (embedEdge (pairOutEmb h12) f₀) hf_mid)
      · -- Alice played `e ∉ innerEdges`: since `outerEdges \ P ⊆ red ∪ blue`, `e ∈ P`!
        have he_out : e ∈ outerEdges (pairOutEmb h12) := Finset.mem_sdiff.mpr ⟨he_board, he_in⟩
        have he_P : e ∈ P := by
          by_contra hnotP
          exact he_not (hout_cov (Finset.mem_sdiff.mpr ⟨he_out, hnotP⟩))
        have hwin_mid :
            WinFrom n false (pull (pairOutEmb h12) blue) (pull (pairOutEmb h12) (red ∪ {e})) := by
          rw [pull_union_outer (pairOutEmb h12) red he_in]; exact hwin
        by_cases hπe_blue : π e ∈ blue
        · have hpair_mid : ∀ x ∈ P, x ∈ red ∪ {e} → π x ∈ blue := by
            intro x hxP hxr
            rcases Finset.mem_union.mp hxr with hxr' | hxe
            · exact hpair x hxP hxr'
            · rw [Finset.mem_singleton.mp hxe]; exact hπe_blue
          exact finish_already_paired hwin_mid hpair_mid
        · -- `π e` is unclaimed! Bob immediately claims `π e`!
          have hπe_P : π e ∈ P := hπ_mem e he_P
          have hπe_out : π e ∈ outerEdges (pairOutEmb h12) := hP_sub hπe_P
          have hπe_board : π e ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp hπe_out).1
          have hπe_not_in : π e ∉ innerEdges (pairOutEmb h12) := (Finset.mem_sdiff.mp hπe_out).2
          have hπe_not_r : π e ∉ red := by
            intro hπr
            have : π (π e) ∈ blue := hpair (π e) hπe_P hπr
            rw [hπ_inv e he_P] at this
            exact he_not_b this
          have hπe_ne : π e ≠ e := hπ_ne e he_P
          have hπe_mid : π e ∈ boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue) := by
            refine Finset.mem_sdiff.mpr ⟨hπe_board, ?_⟩
            simp [hπe_not_r, hπe_ne, hπe_blue]
          have hmid_ne : boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue) ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨π e, hπe_mid⟩
          rw [WinFrom_false_of_nonempty hmid_ne] at hAwin'
          have hpos_mid : 0 < (boardEdges (n + 2) \ ((red ∪ {e}) ∪ blue)).card :=
            Finset.card_pos.mpr ⟨π e, hπe_mid⟩
          have hcard2 : (boardEdges (n + 2) \ ((red ∪ {e}) ∪ (blue ∪ {π e}))).card ≤ m := by
            rw [sdiff_union_right_singleton, Finset.card_erase_of_mem hπe_mid]; omega
          have hblue'_sub : blue ∪ {π e} ⊆ boardEdges (n + 2) :=
            Finset.union_subset hblue_sub (Finset.singleton_subset_iff.mpr hπe_board)
          have hdisj2 : Disjoint (red ∪ {e}) (blue ∪ {π e}) :=
            Finset.disjoint_union_right.mpr ⟨hdisj_mid,
              Finset.disjoint_singleton_right.mpr
                (fun h => (Finset.mem_sdiff.mp hπe_mid).2 (Finset.mem_union_left _ h))⟩
          have hwin_after :
              WinFrom n false (pull (pairOutEmb h12) (blue ∪ {π e}))
                (pull (pairOutEmb h12) (red ∪ {e})) := by
            rw [pull_union_outer (pairOutEmb h12) blue hπe_not_in]; exact hwin_mid
          have hpair_after : ∀ x ∈ P, x ∈ red ∪ {e} → π x ∈ blue ∪ {π e} := by
            intro x hxP hxr
            rcases Finset.mem_union.mp hxr with hxr' | hxe
            · exact Finset.mem_union_left _ (hpair x hxP hxr')
            · rw [Finset.mem_singleton.mp hxe]
              exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          exact bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ hterm m
            hcard2 hred'_sub hblue'_sub hdisj2 hr0' (hb0.trans Finset.subset_union_left)
            (hout_cov_mid.trans (Finset.union_subset_union_right Finset.subset_union_left))
            hwin_after hpair_after (hAwin' (π e) hπe_mid)

/-- Configuration $S_3$ of Malekshahian–Spiro (Figure 7, left). -/
lemma bob_wins_S3 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n)
    {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {w₁ w₂ : Fin n} (hw12 : w₁ ≠ w₂)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n) :
    ¬ WinFrom (n + 2) true
      {s(v₁, pairOutEmb h12 w₁), s(v₂, pairOutEmb h12 w₂)}
      {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀} := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap w₁ w₂
  let U : Finset (Fin n) := Finset.univ.erase w₁
  let p : Fin n → Sym2 (Fin (n + 2)) := fun x => s(v₁, pairOutEmb h12 x)
  let q : Fin n → Sym2 (Fin (n + 2)) := fun x => s(v₂, pairOutEmb h12 (τ x))
  let P : Finset (Sym2 (Fin (n + 2))) := U.image p ∪ U.image q
  let red₀ : Finset (Sym2 (Fin (n + 2))) := {s(v₁, pairOutEmb h12 w₁), s(v₂, pairOutEmb h12 w₂)}
  let blue₀ : Finset (Sym2 (Fin (n + 2))) := {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀}
  let π : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := fun e =>
    if hex1 : ∃ x ∈ U, p x = e then q (Classical.choose hex1)
    else if hex2 : ∃ x ∈ U, q x = e then p (Classical.choose hex2)
    else e
  have hp_inj : Function.Injective p := fun x y hxy => (cross_edge_left_inj h12).mp hxy
  have hq_inj : Function.Injective q := fun x y hxy =>
    τ.injective ((cross_edge_right_inj h12).mp hxy)
  have hp_ne_q : ∀ x y : Fin n, p x ≠ q y := fun x y => cross_edge_left_ne_right h12 x (τ y)
  have hπ_p : ∀ x ∈ U, π (p x) = q x := by
    intro x hx
    have hex1 : ∃ z ∈ U, p z = p x := ⟨x, hx, rfl⟩
    simp only [π, dite_eq_left hex1]
    exact congrArg q (hp_inj (Classical.choose_spec hex1).2)
  have hπ_q : ∀ x ∈ U, π (q x) = p x := by
    intro x hx
    have hno1 : ¬ ∃ z ∈ U, p z = q x := by rintro ⟨z, _, hzx⟩; exact hp_ne_q z x hzx
    have hex2 : ∃ z ∈ U, q z = q x := ⟨x, hx, rfl⟩
    simp only [π, dite_eq_right hno1, dite_eq_left hex2]
    exact congrArg p (hq_inj (Classical.choose_spec hex2).2)
  have hP_sub : P ⊆ outerEdges (pairOutEmb h12) := by
    intro e he
    rcases Finset.mem_union.mp he with hp_mem | hq_mem
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_mem
      exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 x).symm,
        (notMem_innerEdges_of_left h12 _).1⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq_mem
      exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_right h12 _).symm,
        (notMem_innerEdges_of_right h12 _).1⟩
  have hπ_mem : ∀ e ∈ P, π e ∈ P := by
    intro e he
    rcases Finset.mem_union.mp he with hp_mem | hq_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
      rw [hπ_p x hx]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem q hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
      rw [hπ_q x hx]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem p hx)
  have hπ_ne : ∀ e ∈ P, π e ≠ e := by
    intro e he
    rcases Finset.mem_union.mp he with hp_mem | hq_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
      rw [hπ_p x hx]; exact (hp_ne_q x x).symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
      rw [hπ_q x hx]; exact hp_ne_q x x
  have hπ_inv : ∀ e ∈ P, π (π e) = e := by
    intro e he
    rcases Finset.mem_union.mp he with hp_mem | hq_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
      rw [hπ_p x hx, hπ_q x hx]
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
      rw [hπ_q x hx, hπ_p x hx]
  have hout_cov : outerEdges (pairOutEmb h12) \ P ⊆ red₀ ∪ blue₀ := by
    intro e he
    obtain ⟨he_out, he_notP⟩ := Finset.mem_sdiff.mp he
    rcases mem_outerEdges_pairOutEmb_cases h12 he_out with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Finset.mem_union_right _ (by simp [blue₀])
    · by_cases hx : x = w₁
      · subst hx; exact Finset.mem_union_left _ (by simp [red₀])
      · exfalso; exact he_notP (Finset.mem_union_left _
          (Finset.mem_image_of_mem p (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)))
    · by_cases hy : y = w₂
      · subst hy; exact Finset.mem_union_left _ (by simp [red₀])
      · exfalso
        have hτy_ne : τ y ≠ w₁ := by
          intro h1
          have : τ (τ y) = τ w₁ := congrArg τ h1
          simp [τ, Equiv.swap_apply_left] at this
          exact hy this
        have hq_eq : q (τ y) = s(v₂, pairOutEmb h12 y) := by
          dsimp [q, τ]; simp
        exact he_notP (hq_eq ▸ Finset.mem_union_right _
          (Finset.mem_image_of_mem q (Finset.mem_erase.mpr ⟨hτy_ne, Finset.mem_univ _⟩)))
  have hP_disj_r0 : ∀ e ∈ P, e ∉ red₀ := by
    intro e he her0
    simp only [red₀, Finset.mem_insert, Finset.mem_singleton] at her0
    rcases Finset.mem_union.mp he with hp_mem | hq_mem
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
      rcases her0 with h1 | h2
      · exact (Finset.mem_erase.mp hx).1 (hp_inj h1)
      · exact hp_ne_q x w₁ (by simpa [q, τ] using h2)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
      rcases her0 with h1 | h2
      · exact hp_ne_q w₁ x h1.symm
      · have hτx : τ x = w₂ := (cross_edge_right_inj h12).mp h2
        have : τ (τ x) = τ w₂ := congrArg τ hτx
        simp [τ, Equiv.swap_apply_right] at this
        exact (Finset.mem_erase.mp hx).1 this
  have hred0_sub : red₀ ⊆ boardEdges (n + 2) := by
    intro e he
    simp only [red₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 w₁).symm
    · exact mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_right h12 w₂).symm
  have hblue0_sub : blue₀ ⊆ boardEdges (n + 2) := by
    intro e he
    simp only [blue₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_boardEdges_iff.mpr h12
    · exact embedEdge_mem_boardEdges (pairOutEmb h12) he₀
  have he₀_in : embedEdge (pairOutEmb h12) e₀ ∈ innerEdges (pairOutEmb h12) :=
    Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
  have hdisj0 : Disjoint red₀ blue₀ := by
    rw [Finset.disjoint_left]
    intro e her heb
    simp only [red₀, blue₀, Finset.mem_insert, Finset.mem_singleton] at her heb
    rcases her with rfl | rfl <;> rcases heb with h1 | h2
    · exact cross_edge_left_ne_pair h12 w₁ h1
    · exact (notMem_innerEdges_of_left h12 _).1 (h2 ▸ he₀_in)
    · exact cross_edge_right_ne_pair h12 w₂ h1
    · exact (notMem_innerEdges_of_right h12 _).1 (h2 ▸ he₀_in)
  have hwin0 : WinFrom n false (pull (pairOutEmb h12) blue₀) (pull (pairOutEmb h12) red₀) := by
    have hpb : pull (pairOutEmb h12) blue₀ = {e₀} := by
      have h1 : blue₀ = ({s(v₁, v₂)} : Finset _) ∪ {embedEdge (pairOutEmb h12) e₀} := by
        ext x; simp [blue₀]
      rw [h1, pull_union_inner (pairOutEmb h12) _ he₀]
      have h2 : pull (pairOutEmb h12) ({s(v₁, v₂)} : Finset _) = ∅ := by
        simpa [pull_empty] using
          pull_union_outer (pairOutEmb h12) ∅ (notMem_innerEdges_of_left h12 v₂).1
      simp [h2]
    have hpr : pull (pairOutEmb h12) red₀ = ∅ := by
      have h1 : red₀ = ({s(v₁, pairOutEmb h12 w₁)} : Finset _) ∪ {s(v₂, pairOutEmb h12 w₂)} := by
        ext x; simp [red₀]
      rw [h1, pull_union_outer (pairOutEmb h12) _ (notMem_innerEdges_of_right h12 _).1]
      simpa [pull_empty] using
        pull_union_outer (pairOutEmb h12) ∅ (notMem_innerEdges_of_left h12 _).1
    rw [hpb, hpr]
    exact WinFrom_first_any h he₀
  refine bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ ?_
    _ le_rfl hred0_sub hblue0_sub hdisj0 (Finset.Subset.refl _) (Finset.Subset.refl _)
    hout_cov hwin0 (fun e he her => (hP_disj_r0 e he her).elim)
  -- Terminal verification for `S_3`:
  intro red blue hcov hdisj _ hblue0 hwin_term hpair
  have hv12_blue : s(v₁, v₂) ∈ blue := hblue0 (by simp [blue₀])
  have hv12_not_red : s(v₁, v₂) ∉ red := Finset.disjoint_right.mp hdisj hv12_blue
  -- 1. `(graphOf red).degree v₁ ≤ (graphOf blue).maxDegree`:
  have hdeg_v1 : (graphOf red).degree v₁ ≤ (graphOf blue).maxDegree := by
    have hr1 := degree_v1_eq h12 red
    have hb2 := degree_v2_eq h12 blue
    simp only [hv12_not_red, ↓reduceIte, zero_add, hv12_blue] at hr1 hb2
    have hsub1 : (Finset.univ.filter (fun x : Fin n => p x ∈ red)).erase w₁ ⊆ U.filter (fun x => p x ∈ red) := by
      intro x hx; simp [U, Finset.mem_erase, Finset.mem_filter] at hx ⊢; exact hx
    have hinj1 : ((U.filter (fun x => p x ∈ red)).image τ) ⊆
        Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ blue) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxU, hpxr⟩ := Finset.mem_filter.mp hx
      have hqxb : q x ∈ blue := by
        rw [← hπ_p x hxU]
        exact hpair (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem p hxU)) hpxr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqxb⟩
    have hcard_er : (Finset.univ.filter (fun x : Fin n => p x ∈ red)).card ≤
        ((Finset.univ.filter (fun x : Fin n => p x ∈ red)).erase w₁).card + 1 := by
      by_cases hw : w₁ ∈ Finset.univ.filter (fun x : Fin n => p x ∈ red)
      · rw [Finset.card_erase_of_mem hw]; omega
      · rw [Finset.erase_eq_of_notMem hw]; omega
    have hcard_im : (U.filter (fun x => p x ∈ red)).card ≤
        (Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ blue)).card := by
      rw [← Finset.card_image_of_injective _ τ.injective]
      exact Finset.card_le_card hinj1
    have hle_er := Finset.card_le_card hsub1
    have hv2_le := (graphOf blue).degree_le_maxDegree v₂
    dsimp [p] at hr1 hcard_er hle_er hcard_im
    omega
  -- 2. `(graphOf red).degree v₂ ≤ (graphOf blue).maxDegree`:
  have hdeg_v2 : (graphOf red).degree v₂ ≤ (graphOf blue).maxDegree := by
    have hr2 := degree_v2_eq h12 red
    have hb1 := degree_v1_eq h12 blue
    simp only [hv12_not_red, ↓reduceIte, zero_add, hv12_blue] at hr2 hb1
    have hsub2 : ((Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ red)).erase w₂).image τ ⊆
        Finset.univ.filter (fun x : Fin n => s(v₁, pairOutEmb h12 x) ∈ blue) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy_ne, hyr⟩ := Finset.mem_erase.mp hy
      have hyr' : s(v₂, pairOutEmb h12 y) ∈ red := (Finset.mem_filter.mp hyr).2
      have hτy_U : τ y ∈ U := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h1
        have : τ (τ y) = τ w₁ := congrArg τ h1
        simp [τ, Equiv.swap_apply_left] at this
        exact hy_ne this
      have hq_eq : q (τ y) = s(v₂, pairOutEmb h12 y) := by dsimp [q, τ]; simp
      have hpb : p (τ y) ∈ blue := by
        rw [← hπ_q (τ y) hτy_U]
        exact hpair (q (τ y)) (Finset.mem_union_right _ (Finset.mem_image_of_mem q hτy_U))
          (hq_eq ▸ hyr')
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩
    have hcard_er : (Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ red)).card ≤
        ((Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ red)).erase w₂).card + 1 := by
      by_cases hw : w₂ ∈ Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ red)
      · rw [Finset.card_erase_of_mem hw]; omega
      · rw [Finset.erase_eq_of_notMem hw]; omega
    have hcard_im : ((Finset.univ.filter (fun y : Fin n => s(v₂, pairOutEmb h12 y) ∈ red)).erase w₂).card ≤
        (Finset.univ.filter (fun x : Fin n => s(v₁, pairOutEmb h12 x) ∈ blue)).card := by
      rw [← Finset.card_image_of_injective _ τ.injective]
      exact Finset.card_le_card hsub2
    have hv1_le := (graphOf blue).degree_le_maxDegree v₁
    omega
  -- 3. Inner vertices via `inner_degrees_le_maxDegree_blue`:
  have hw2_U : w₂ ∈ U := Finset.mem_erase.mpr ⟨hw12.symm, Finset.mem_univ _⟩
  have hspec_or : p w₂ ∈ blue ∨ q w₂ ∈ blue := by
    have hp_board : p w₂ ∈ boardEdges (n + 2) :=
      mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 w₂).symm
    rcases Finset.mem_union.mp (hcov hp_board) with hpr | hpb
    · apply Or.inr
      rw [← hπ_p w₂ hw2_U]
      exact hpair (p w₂) (Finset.mem_union_left _ (Finset.mem_image_of_mem p hw2_U)) hpr
    · exact Or.inl hpb
  have hnon_w : ∀ x : Fin n, x ≠ w₁ → x ≠ w₂ →
      s(v₁, pairOutEmb h12 x) ∈ blue ∨ s(v₂, pairOutEmb h12 x) ∈ blue := by
    intro x hx1 hx2
    have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩
    have hτx : τ x = x := Equiv.swap_apply_of_ne_of_ne hx1 hx2
    have hp_board : p x ∈ boardEdges (n + 2) :=
      mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 x).symm
    rcases Finset.mem_union.mp (hcov hp_board) with hpr | hpb
    · apply Or.inr
      have hqb : q x ∈ blue := by
        rw [← hπ_p x hxU]
        exact hpair (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem p hxU)) hpr
      dsimp [q] at hqb
      rwa [hτx] at hqb
    · exact Or.inl hpb
  have hinner : ∀ x : Fin n, (graphOf red).degree (pairOutEmb h12 x) ≤ (graphOf blue).maxDegree := by
    rcases hspec_or with hpw2 | hqw2
    · refine inner_degrees_le_maxDegree_blue hn h12 hcov hdisj hwin_term w₁ (fun x hx1 => ?_)
      by_cases hx2 : x = w₂
      · subst hx2; exact Or.inl hpw2
      · exact hnon_w x hx1 hx2
    · refine inner_degrees_le_maxDegree_blue hn h12 hcov hdisj hwin_term w₂ (fun x hx2 => ?_)
      by_cases hx1 : x = w₁
      · subst hx1
        have : s(v₂, pairOutEmb h12 x) ∈ blue := by
          dsimp [q, τ] at hqw2
          rwa [Equiv.swap_apply_right] at hqw2
        exact Or.inr this
      · exact hnon_w x hx1 hx2
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  by_cases hu1 : u = v₁
  · subst hu1; exact hdeg_v1
  · by_cases hu2 : u = v₂
    · subst hu2; exact hdeg_v2
    · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hu1 hu2
      exact hinner x

/-- Configuration $S_4$ of Malekshahian–Spiro (Figure 7, right). -/
lemma bob_wins_S4 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n)
    {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {w₁ w₂ : Fin n} (hw12 : w₁ ≠ w₂)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n) :
    ¬ WinFrom (n + 2) true
      {s(v₂, pairOutEmb h12 w₁), s(v₂, pairOutEmb h12 w₂)}
      {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀} := by
  let U : Finset (Fin n) := (Finset.univ.erase w₁).erase w₂
  let p : Fin n → Sym2 (Fin (n + 2)) := fun x => s(v₁, pairOutEmb h12 x)
  let q : Fin n → Sym2 (Fin (n + 2)) := fun x => s(v₂, pairOutEmb h12 x)
  let P : Finset (Sym2 (Fin (n + 2))) := (U.image p ∪ U.image q) ∪ {p w₁, p w₂}
  let red₀ : Finset (Sym2 (Fin (n + 2))) := {q w₁, q w₂}
  let blue₀ : Finset (Sym2 (Fin (n + 2))) := {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀}
  let π : Sym2 (Fin (n + 2)) → Sym2 (Fin (n + 2)) := fun e =>
    if e = p w₁ then p w₂
    else if e = p w₂ then p w₁
    else if hex1 : ∃ x ∈ U, p x = e then q (Classical.choose hex1)
    else if hex2 : ∃ x ∈ U, q x = e then p (Classical.choose hex2)
    else e
  have hp_inj : Function.Injective p := fun x y hxy => (cross_edge_left_inj h12).mp hxy
  have hq_inj : Function.Injective q := fun x y hxy => (cross_edge_right_inj h12).mp hxy
  have hp_ne_q : ∀ x y : Fin n, p x ≠ q y := fun x y => cross_edge_left_ne_right h12 x y
  have hpw12_ne : p w₁ ≠ p w₂ := hp_inj.ne hw12
  have hπ_pw1 : π (p w₁) = p w₂ := by simp [π]
  have hπ_pw2 : π (p w₂) = p w₁ := by simp [π, hpw12_ne.symm]
  have hπ_pU : ∀ x ∈ U, π (p x) = q x := by
    intro x hx
    have hxw2 : x ≠ w₂ := (Finset.mem_erase.mp hx).1
    have hxw1 : x ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hex1 : ∃ z ∈ U, p z = p x := ⟨x, hx, rfl⟩
    simp only [π, hp_inj.ne hxw1, hp_inj.ne hxw2, ↓reduceIte, dite_eq_left hex1]
    exact congrArg q (hp_inj (Classical.choose_spec hex1).2)
  have hπ_qU : ∀ x ∈ U, π (q x) = p x := by
    intro x hx
    have hno1 : ¬ ∃ z ∈ U, p z = q x := by rintro ⟨z, _, hzx⟩; exact hp_ne_q z x hzx
    have hex2 : ∃ z ∈ U, q z = q x := ⟨x, hx, rfl⟩
    simp only [π, (hp_ne_q w₁ x).symm, (hp_ne_q w₂ x).symm, ↓reduceIte,
      dite_eq_right hno1, dite_eq_left hex2]
    exact congrArg p (hq_inj (Classical.choose_spec hex2).2)
  have hP_sub : P ⊆ outerEdges (pairOutEmb h12) := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hp_mem | hq_mem
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_mem
        exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 x).symm,
          (notMem_innerEdges_of_left h12 _).1⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq_mem
        exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_right h12 x).symm,
          (notMem_innerEdges_of_right h12 _).1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 w₁).symm,
          (notMem_innerEdges_of_left h12 _).1⟩
      · exact Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 w₂).symm,
          (notMem_innerEdges_of_left h12 _).1⟩
  have hπ_mem : ∀ e ∈ P, π e ∈ P := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hp_mem | hq_mem
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
        rw [hπ_pU x hx]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hx))
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
        rw [hπ_qU x hx]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hx))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rw [hπ_pw1]; exact Finset.mem_union_right _ (by simp)
      · rw [hπ_pw2]; exact Finset.mem_union_right _ (by simp)
  have hπ_ne : ∀ e ∈ P, π e ≠ e := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hp_mem | hq_mem
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
        rw [hπ_pU x hx]; exact (hp_ne_q x x).symm
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
        rw [hπ_qU x hx]; exact hp_ne_q x x
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rw [hπ_pw1]; exact hpw12_ne.symm
      · rw [hπ_pw2]; exact hpw12_ne
  have hπ_inv : ∀ e ∈ P, π (π e) = e := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hp_mem | hq_mem
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp_mem
        rw [hπ_pU x hx, hπ_qU x hx]
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
        rw [hπ_qU x hx, hπ_pU x hx]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · rw [hπ_pw1, hπ_pw2]
      · rw [hπ_pw2, hπ_pw1]
  have hout_cov : outerEdges (pairOutEmb h12) \ P ⊆ red₀ ∪ blue₀ := by
    intro e he
    obtain ⟨he_out, he_notP⟩ := Finset.mem_sdiff.mp he
    rcases mem_outerEdges_pairOutEmb_cases h12 he_out with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Finset.mem_union_right _ (by simp [blue₀])
    · exfalso
      by_cases hx1 : x = w₁
      · subst hx1; exact he_notP (Finset.mem_union_right _ (by simp [p]))
      · by_cases hx2 : x = w₂
        · subst hx2; exact he_notP (Finset.mem_union_right _ (by simp [p]))
        · have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩
          exact he_notP (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hxU)))
    · by_cases hy1 : y = w₁
      · subst hy1; exact Finset.mem_union_left _ (by simp [red₀, q])
      · by_cases hy2 : y = w₂
        · subst hy2; exact Finset.mem_union_left _ (by simp [red₀, q])
        · exfalso
          have hyU : y ∈ U := Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ _⟩⟩
          exact he_notP (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hyU)))
  have hP_disj_r0 : ∀ e ∈ P, e ∉ red₀ := by
    intro e he her0
    simp only [red₀, Finset.mem_insert, Finset.mem_singleton] at her0
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hp_mem | hq_mem
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp_mem
        rcases her0 with h' | h' <;> exact hp_ne_q x _ h'
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq_mem
        rcases her0 with h' | h'
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (hq_inj h')
        · exact (Finset.mem_erase.mp hx).1 (hq_inj h')
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> rcases her0 with h' | h' <;> exact hp_ne_q _ _ h'
  have hred0_sub : red₀ ⊆ boardEdges (n + 2) := by
    intro e he
    simp only [red₀, q, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_right h12 w₁).symm
    · exact mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_right h12 w₂).symm
  have hblue0_sub : blue₀ ⊆ boardEdges (n + 2) := by
    intro e he
    simp only [blue₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_boardEdges_iff.mpr h12
    · exact embedEdge_mem_boardEdges (pairOutEmb h12) he₀
  have he₀_in : embedEdge (pairOutEmb h12) e₀ ∈ innerEdges (pairOutEmb h12) :=
    Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
  have hdisj0 : Disjoint red₀ blue₀ := by
    rw [Finset.disjoint_left]
    intro e her heb
    simp only [red₀, blue₀, q, Finset.mem_insert, Finset.mem_singleton] at her heb
    rcases her with rfl | rfl <;> rcases heb with h1 | h2
    · exact cross_edge_right_ne_pair h12 w₁ h1
    · exact (notMem_innerEdges_of_right h12 _).1 (h2 ▸ he₀_in)
    · exact cross_edge_right_ne_pair h12 w₂ h1
    · exact (notMem_innerEdges_of_right h12 _).1 (h2 ▸ he₀_in)
  have hwin0 : WinFrom n false (pull (pairOutEmb h12) blue₀) (pull (pairOutEmb h12) red₀) := by
    have hpb : pull (pairOutEmb h12) blue₀ = {e₀} := by
      have h1 : blue₀ = ({s(v₁, v₂)} : Finset _) ∪ {embedEdge (pairOutEmb h12) e₀} := by
        ext x; simp [blue₀]
      rw [h1, pull_union_inner (pairOutEmb h12) _ he₀]
      have h2 : pull (pairOutEmb h12) ({s(v₁, v₂)} : Finset _) = ∅ := by
        simpa [pull_empty] using
          pull_union_outer (pairOutEmb h12) ∅ (notMem_innerEdges_of_left h12 v₂).1
      simp [h2]
    have hpr : pull (pairOutEmb h12) red₀ = ∅ := by
      have h1 : red₀ = ({q w₁} : Finset _) ∪ {q w₂} := by ext x; simp [red₀]
      rw [h1, pull_union_outer (pairOutEmb h12) _ (notMem_innerEdges_of_right h12 _).1]
      simpa [pull_empty] using
        pull_union_outer (pairOutEmb h12) ∅ (notMem_innerEdges_of_right h12 _).1
    rw [hpb, hpr]
    exact WinFrom_first_any h he₀
  refine bob_wins_paired_from h12 P hP_sub π hπ_mem hπ_ne hπ_inv red₀ blue₀ ?_
    _ le_rfl hred0_sub hblue0_sub hdisj0 (Finset.Subset.refl _) (Finset.Subset.refl _)
    hout_cov hwin0 (fun e he her => (hP_disj_r0 e he her).elim)
  -- Terminal verification for `S_4`:
  intro red blue hcov hdisj _ hblue0 hwin_term hpair
  have hv12_blue : s(v₁, v₂) ∈ blue := hblue0 (by simp [blue₀])
  have hv12_not_red : s(v₁, v₂) ∉ red := Finset.disjoint_right.mp hdisj hv12_blue
  have hpw1_P : p w₁ ∈ P := Finset.mem_union_right _ (by simp)
  have hspec_blue : p w₁ ∈ blue ∨ p w₂ ∈ blue := by
    have hpw1_board : p w₁ ∈ boardEdges (n + 2) :=
      mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 w₁).symm
    rcases Finset.mem_union.mp (hcov hpw1_board) with hr | hb
    · apply Or.inr
      rw [← hπ_pw1]
      exact hpair (p w₁) hpw1_P hr
    · exact Or.inl hb
  have hspec_not_both_red : ¬ (p w₁ ∈ red ∧ p w₂ ∈ red) := by
    rintro ⟨hr1, hr2⟩
    have hb2 : p w₂ ∈ blue := by rw [← hπ_pw1]; exact hpair (p w₁) hpw1_P hr1
    exact Finset.disjoint_left.mp hdisj hr2 hb2
  -- Partition `Finset.univ : Finset (Fin n)` into `U ∪ {w₁, w₂}` (disjoint!):
  have hU_disj : Disjoint U ({w₁, w₂} : Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro x hxU hxw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxw
    rcases hxw with rfl | rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1 rfl
    · exact (Finset.mem_erase.mp hxU).1 rfl
  have hU_union : U ∪ ({w₁, w₂} : Finset (Fin n)) = Finset.univ := by
    ext x
    simp only [U, Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h1 : x = w₁
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : x = w₂
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h2, h1⟩
  -- 1. `(graphOf red).degree v₁ ≤ (graphOf blue).maxDegree`:
  have hdeg_v1 : (graphOf red).degree v₁ ≤ (graphOf blue).maxDegree := by
    have hr1 := degree_v1_eq h12 red
    have hb2 := degree_v2_eq h12 blue
    simp only [hv12_not_red, ↓reduceIte, zero_add, hv12_blue] at hr1 hb2
    have hsplit_r1 : (Finset.univ.filter (fun x : Fin n => p x ∈ red)).card =
        (U.filter (fun x => p x ∈ red)).card +
        (({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ red)).card := by
      rw [← hU_union, Finset.filter_union,
        Finset.card_union_of_disjoint (hU_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hw_r1_le : (({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ red)).card ≤ 1 := by
      by_cases h1 : p w₁ ∈ red
      · have h2 : p w₂ ∉ red := fun h2 => hspec_not_both_red ⟨h1, h2⟩
        have hsub : ({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ red) ⊆ {w₁} := by
          intro x hx
          obtain ⟨hxw, hxr⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hxw with rfl | hx2
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hx2] at hxr
            exact (h2 hxr).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : ({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ red) ⊆ {w₂} := by
          intro x hx
          obtain ⟨hxw, hxr⟩ := Finset.mem_filter.mp hx
          rcases Finset.mem_insert.mp hxw with rfl | hx2
          · exact (h1 hxr).elim
          · exact hx2
        exact (Finset.card_le_card hsub).trans (by simp)
    have hU_le : (U.filter (fun x => p x ∈ red)).card ≤
        (Finset.univ.filter (fun x : Fin n => q x ∈ blue)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxU, hpxr⟩ := Finset.mem_filter.mp hx
      have hqxb : q x ∈ blue := by
        rw [← hπ_pU x hxU]
        exact hpair (p x) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hxU))) hpxr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqxb⟩
    have hv2_le := (graphOf blue).degree_le_maxDegree v₂
    dsimp [p, q] at hr1 hb2 hsplit_r1 hU_le hw_r1_le
    omega
  -- 2. `(graphOf red).degree v₂ ≤ (graphOf blue).maxDegree`:
  have hdeg_v2 : (graphOf red).degree v₂ ≤ (graphOf blue).maxDegree := by
    have hr2 := degree_v2_eq h12 red
    have hb1 := degree_v1_eq h12 blue
    simp only [hv12_not_red, ↓reduceIte, zero_add, hv12_blue] at hr2 hb1
    have hsplit_r2 : (Finset.univ.filter (fun x : Fin n => q x ∈ red)).card =
        (U.filter (fun x => q x ∈ red)).card +
        (({w₁, w₂} : Finset (Fin n)).filter (fun x => q x ∈ red)).card := by
      rw [← hU_union, Finset.filter_union,
        Finset.card_union_of_disjoint (hU_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hsplit_b1 : (Finset.univ.filter (fun x : Fin n => p x ∈ blue)).card =
        (U.filter (fun x => p x ∈ blue)).card +
        (({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ blue)).card := by
      rw [← hU_union, Finset.filter_union,
        Finset.card_union_of_disjoint (hU_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hw_r2_le : (({w₁, w₂} : Finset (Fin n)).filter (fun x => q x ∈ red)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hw12])
    have hw_b1_ge : 1 ≤ (({w₁, w₂} : Finset (Fin n)).filter (fun x => p x ∈ blue)).card := by
      rcases hspec_blue with hb1' | hb2'
      · exact Finset.one_le_card.mpr ⟨w₁, Finset.mem_filter.mpr ⟨by simp, hb1'⟩⟩
      · exact Finset.one_le_card.mpr ⟨w₂, Finset.mem_filter.mpr ⟨by simp, hb2'⟩⟩
    have hU_le : (U.filter (fun x => q x ∈ red)).card ≤ (U.filter (fun x => p x ∈ blue)).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxU, hqxr⟩ := Finset.mem_filter.mp hx
      have hpxb : p x ∈ blue := by
        rw [← hπ_qU x hxU]
        exact hpair (q x) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem q hxU))) hqxr
      exact Finset.mem_filter.mpr ⟨hxU, hpxb⟩
    have hv1_le := (graphOf blue).degree_le_maxDegree v₁
    dsimp [p, q] at hr2 hb1 hsplit_r2 hsplit_b1 hw_r2_le hw_b1_ge hU_le
    omega
  -- 3. Inner vertices via `inner_degrees_le_maxDegree_blue`:
  have hnon_w : ∀ x : Fin n, x ≠ w₁ → x ≠ w₂ → p x ∈ blue ∨ q x ∈ blue := by
    intro x hx1 hx2
    have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ _⟩⟩
    have hp_board : p x ∈ boardEdges (n + 2) :=
      mk_mem_boardEdges_iff.mpr (pairOutEmb_ne_left h12 x).symm
    rcases Finset.mem_union.mp (hcov hp_board) with hpr | hpb
    · apply Or.inr
      rw [← hπ_pU x hxU]
      exact hpair (p x) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p hxU))) hpr
    · exact Or.inl hpb
  have hinner : ∀ x : Fin n, (graphOf red).degree (pairOutEmb h12 x) ≤ (graphOf blue).maxDegree := by
    rcases hspec_blue with hpw1 | hpw2
    · refine inner_degrees_le_maxDegree_blue hn h12 hcov hdisj hwin_term w₂ (fun x hx2 => ?_)
      by_cases hx1 : x = w₁
      · subst hx1; exact Or.inl hpw1
      · exact hnon_w x hx1 hx2
    · refine inner_degrees_le_maxDegree_blue hn h12 hcov hdisj hwin_term w₁ (fun x hx1 => ?_)
      by_cases hx2 : x = w₂
      · subst hx2; exact Or.inl hpw2
      · exact hnon_w x hx1 hx2
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro u
  by_cases hu1 : u = v₁
  · subst hu1; exact hdeg_v1
  · by_cases hu2 : u = v₂
    · subst hu2; exact hdeg_v2
    · obtain ⟨x, rfl⟩ := exists_pairOutEmb_eq h12 hu1 hu2
      exact hinner x

lemma exists_notMem_finset {N : ℕ} (S : Finset (Fin N)) (hcard : S.card < N) :
    ∃ z : Fin N, z ∉ S := by
  have hlt : S.card < (Finset.univ : Finset (Fin N)).card := by simpa using hcard
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, hz⟩

/-- Helper dispatching Move 4 when `{v₁, v₂}` is still unclaimed and `b₁ = embedEdge ι e₀`. -/
lemma play_move4_S3 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n)
    {e₁ b₁ e₂ : Sym2 (Fin (n + 2))}
    (hA3 : WinFrom (n + 2) false ({e₁} ∪ {e₂}) {b₁})
    {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {w₁ w₂ : Fin n} (hw12 : w₁ ≠ w₂)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n)
    (hred_eq : ({e₁} ∪ {e₂} : Finset _) = {s(v₁, pairOutEmb h12 w₁), s(v₂, pairOutEmb h12 w₂)})
    (hb1_eq : b₁ = embedEdge (pairOutEmb h12) e₀) :
    False := by
  have hv12_board : s(v₁, v₂) ∈ boardEdges (n + 2) := mk_mem_boardEdges_iff.mpr h12
  have hv12_not_red : s(v₁, v₂) ∉ ({e₁} ∪ {e₂} : Finset _) := by
    rw [hred_eq]
    simp [(cross_edge_left_ne_pair h12 w₁).symm, (cross_edge_right_ne_pair h12 w₂).symm]
  have hv12_ne_b1 : s(v₁, v₂) ≠ b₁ := by
    rw [hb1_eq]
    intro heq
    exact (notMem_innerEdges_of_left h12 v₂).1 (heq ▸ Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩)
  have hv12_free : s(v₁, v₂) ∈ boardEdges (n + 2) \ (({e₁} ∪ {e₂}) ∪ {b₁}) := by
    refine Finset.mem_sdiff.mpr ⟨hv12_board, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hr | hb
    · exact hv12_not_red hr
    · exact hv12_ne_b1 (Finset.mem_singleton.mp hb)
  have hfree3 : boardEdges (n + 2) \ (({e₁} ∪ {e₂}) ∪ {b₁}) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨_, hv12_free⟩
  rw [WinFrom_false_of_nonempty hfree3] at hA3
  have hA4 := hA3 s(v₁, v₂) hv12_free
  have hb_set : ({b₁} ∪ {s(v₁, v₂)} : Finset _) = {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀} := by
    rw [hb1_eq]; ext x; simp [or_comm]
  rw [hred_eq, hb_set] at hA4
  exact bob_wins_S3 hn h h12 hw12 he₀ hA4

/-- Helper dispatching Move 4 into $S_4$ when `{v₁, v₂}` is unclaimed and `b₁ = embedEdge ι e₀`. -/
lemma play_move4_S4 {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n)
    {e₁ b₁ e₂ : Sym2 (Fin (n + 2))}
    (hA3 : WinFrom (n + 2) false ({e₁} ∪ {e₂}) {b₁})
    {v₁ v₂ : Fin (n + 2)} (h12 : v₁ ≠ v₂)
    {w₁ w₂ : Fin n} (hw12 : w₁ ≠ w₂)
    {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∈ boardEdges n)
    (hred_eq : ({e₁} ∪ {e₂} : Finset _) = {s(v₂, pairOutEmb h12 w₁), s(v₂, pairOutEmb h12 w₂)})
    (hb1_eq : b₁ = embedEdge (pairOutEmb h12) e₀) :
    False := by
  have hv12_board : s(v₁, v₂) ∈ boardEdges (n + 2) := mk_mem_boardEdges_iff.mpr h12
  have hv12_not_red : s(v₁, v₂) ∉ ({e₁} ∪ {e₂} : Finset _) := by
    rw [hred_eq]
    simp [(cross_edge_right_ne_pair h12 w₁).symm, (cross_edge_right_ne_pair h12 w₂).symm]
  have hv12_ne_b1 : s(v₁, v₂) ≠ b₁ := by
    rw [hb1_eq]
    intro heq
    exact (notMem_innerEdges_of_left h12 v₂).1 (heq ▸ Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩)
  have hv12_free : s(v₁, v₂) ∈ boardEdges (n + 2) \ (({e₁} ∪ {e₂}) ∪ {b₁}) := by
    refine Finset.mem_sdiff.mpr ⟨hv12_board, fun hmem => ?_⟩
    rcases Finset.mem_union.mp hmem with hr | hb
    · exact hv12_not_red hr
    · exact hv12_ne_b1 (Finset.mem_singleton.mp hb)
  have hfree3 : boardEdges (n + 2) \ (({e₁} ∪ {e₂}) ∪ {b₁}) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨_, hv12_free⟩
  rw [WinFrom_false_of_nonempty hfree3] at hA3
  have hA4 := hA3 s(v₁, v₂) hv12_free
  have hb_set : ({b₁} ∪ {s(v₁, v₂)} : Finset _) = {s(v₁, v₂), embedEdge (pairOutEmb h12) e₀} := by
    rw [hb1_eq]; ext x; simp [or_comm]
  rw [hred_eq, hb_set] at hA4
  exact bob_wins_S4 hn h h12 hw12 he₀ hA4

/-- Proposition 10 of Malekshahian–Spiro (`arXiv:2410.18304`):
If Alice wins `Star(n)` for `n ≥ 3`, then Bob wins `Star(n + 2)`. -/
theorem not_aliceWinsStar_add_two {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 2) := by
  rw [AliceWinsStar_iff_WinFrom]
  intro hA
  have h01 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ ⟨1, by omega⟩ := by simp
  have hfree0 : boardEdges (n + 2) \ (∅ ∪ ∅) ≠ ∅ := by
    simp only [Finset.union_idempotent, Finset.sdiff_empty]
    exact Finset.nonempty_iff_ne_empty.mp ⟨_, mk_mem_boardEdges_iff.mpr h01⟩
  rw [WinFrom_true_of_nonempty hfree0] at hA
  obtain ⟨e₁, he₁, hA1⟩ := hA
  simp only [Finset.union_idempotent, Finset.sdiff_empty, Finset.empty_union] at he₁ hA1
  induction e₁ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mk_mem_boardEdges_iff.mp he₁
    -- Move 2 (Bob): pick `c ∉ {a, b}` and claim `b₁ = s(a, c)`.
    obtain ⟨c, hc_not⟩ := exists_notMem_finset ({a, b} : Finset (Fin (n + 2)))
      (by rw [Finset.card_pair hab]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hc_not
    obtain ⟨hca, hcb⟩ := hc_not
    have hb1_board : s(a, c) ∈ boardEdges (n + 2) := mk_mem_boardEdges_iff.mpr hca.symm
    have hb1_ne_e1 : s(a, c) ≠ s(a, b) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hcb h2
      · exact hab h1
    have hb1_free : s(a, c) ∈ boardEdges (n + 2) \ ({s(a, b)} ∪ ∅) := by
      refine Finset.mem_sdiff.mpr ⟨hb1_board, ?_⟩
      simp [hb1_ne_e1]
    have hfree1 : boardEdges (n + 2) \ ({s(a, b)} ∪ ∅) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨_, hb1_free⟩
    rw [WinFrom_false_of_nonempty hfree1] at hA1
    have hA2 := hA1 s(a, c) hb1_free
    simp only [Finset.empty_union] at hA2
    -- Move 3 (Alice): claims `e₂ ∈ boardEdges (n + 2) \ ({s(a, b)} ∪ {s(a, c)})`.
    have hbc_free : s(b, c) ∈ boardEdges (n + 2) \ ({s(a, b)} ∪ {s(a, c)}) := by
      refine Finset.mem_sdiff.mpr ⟨mk_mem_boardEdges_iff.mpr hcb.symm, ?_⟩
      simp only [Finset.mem_union, Finset.mem_singleton, Sym2.eq_iff]
      rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
      · exact hab.symm h1
      · exact hca h2
      · exact hab.symm h1
      · exact hca h2
    have hfree2 : boardEdges (n + 2) \ ({s(a, b)} ∪ {s(a, c)}) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨_, hbc_free⟩
    rw [WinFrom_true_of_nonempty hfree2] at hA2
    obtain ⟨e₂, he₂_free, hA3⟩ := hA2
    have he₂_board : e₂ ∈ boardEdges (n + 2) := (Finset.mem_sdiff.mp he₂_free).1
    have he₂_not : e₂ ∉ ({s(a, b)} : Finset _) ∪ {s(a, c)} := (Finset.mem_sdiff.mp he₂_free).2
    have he₂_ne_ab : e₂ ≠ s(a, b) := fun h => he₂_not (by simp [h])
    have he₂_ne_ac : e₂ ≠ s(a, c) := fun h => he₂_not (by simp [h])
    -- Case 1: `e₂ = s(b, c)` (triangle `{a, b, c}` -> `S_4` with `v₁ = d, v₂ = b`)
    by_cases h_bc : e₂ = s(b, c)
    · subst h_bc
      obtain ⟨d, hd_not⟩ := exists_notMem_finset ({a, b, c} : Finset (Fin (n + 2)))
        ((Finset.card_le_three).trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hd_not
      obtain ⟨hda, hdb, hdc⟩ := hd_not
      obtain ⟨w₁, hw₁⟩ := exists_pairOutEmb_eq hdb hda.symm hab
      obtain ⟨w₂, hw₂⟩ := exists_pairOutEmb_eq hdb hdc.symm hcb
      have hw12 : w₁ ≠ w₂ := fun h => hca.symm (by rw [← hw₁, ← hw₂, h])
      refine play_move4_S4 hn h hA3 hdb hw12 (mk_mem_boardEdges_iff.mpr hw12) ?_ ?_
      · rw [hw₁, hw₂]; ext x; simp [Sym2.eq_swap]
      · simp [embedEdge_mk, hw₁, hw₂]
    -- Case 2: `a ∈ e₂` (`e₂ = s(a, d)` with `d ∉ {a, b, c}` -> `S_4` with `v₁ = c, v₂ = a`, `b₁ = s(v₁, v₂)`!)
    · by_cases h_a : a ∈ e₂
      · obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp h_a
        have had : a ≠ d := mk_mem_boardEdges_iff.mp he₂_board
        have hdb : d ≠ b := fun h => he₂_ne_ab (by rw [h])
        have hdc : d ≠ c := fun h => he₂_ne_ac (by rw [h])
        obtain ⟨w₁, hw₁⟩ := exists_pairOutEmb_eq hca hcb.symm hab.symm
        obtain ⟨w₂, hw₂⟩ := exists_pairOutEmb_eq hca hdc had.symm
        have hw12 : w₁ ≠ w₂ := fun h => hdb.symm (by rw [← hw₁, ← hw₂, h])
        let e₀ : Sym2 (Fin n) := s(w₁, w₂)
        have he₀ : e₀ ∈ boardEdges n := mk_mem_boardEdges_iff.mpr hw12
        have hf_board : embedEdge (pairOutEmb hca) e₀ ∈ boardEdges (n + 2) :=
          embedEdge_mem_boardEdges (pairOutEmb hca) he₀
        have hf_in : embedEdge (pairOutEmb hca) e₀ ∈ innerEdges (pairOutEmb hca) :=
          Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩
        have hf_free : embedEdge (pairOutEmb hca) e₀ ∈
            boardEdges (n + 2) \ (({s(a, b)} ∪ {s(a, d)}) ∪ {s(a, c)}) := by
          refine Finset.mem_sdiff.mpr ⟨hf_board, ?_⟩
          simp only [Finset.mem_union, Finset.mem_singleton]
          rintro ((h1 | h2) | h3)
          · exact (notMem_innerEdges_of_right hca b).1 (h1 ▸ hf_in)
          · exact (notMem_innerEdges_of_right hca d).1 (h2 ▸ hf_in)
          · exact (notMem_innerEdges_of_right hca c).1 (h3 ▸ hf_in)
        have hfree3 : boardEdges (n + 2) \ (({s(a, b)} ∪ {s(a, d)}) ∪ {s(a, c)}) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨_, hf_free⟩
        rw [WinFrom_false_of_nonempty hfree3] at hA3
        have hA4 := hA3 (embedEdge (pairOutEmb hca) e₀) hf_free
        have hr_set : ({s(a, b)} ∪ {s(a, d)} : Finset _) =
            {s(a, pairOutEmb hca w₁), s(a, pairOutEmb hca w₂)} := by
          rw [hw₁, hw₂]; ext x; simp
        have hb_set : ({s(a, c)} ∪ {embedEdge (pairOutEmb hca) e₀} : Finset _) =
            {s(c, a), embedEdge (pairOutEmb hca) e₀} := by
          ext x; simp [Sym2.eq_swap]
        rw [hr_set, hb_set] at hA4
        exact bob_wins_S4 hn h hca hw12 he₀ hA4
      -- Case 3: `b ∈ e₂` (`e₂ = s(b, d)` with `d ∉ {a, b, c}` -> `S_4` with `v₁ = z, v₂ = b`)
      · by_cases h_b : b ∈ e₂
        · obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp h_b
          have hbd : b ≠ d := mk_mem_boardEdges_iff.mp he₂_board
          have hda : d ≠ a := fun h => h_a (by simp [h])
          have hdc : d ≠ c := fun h => h_bc (by rw [h])
          have hcard4 : ({a, b, c, d} : Finset (Fin (n + 2))).card ≤ 4 := by
            calc ({a, b, c, d} : Finset _).card
              _ ≤ ({b, c, d} : Finset _).card + 1 := Finset.card_insert_le _ _
              _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
              _ = 4 := rfl
          obtain ⟨z, hz_not⟩ := exists_notMem_finset ({a, b, c, d} : Finset (Fin (n + 2)))
            (hcard4.trans_lt (by omega))
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hz_not
          obtain ⟨hza, hzb, hzc, hzd⟩ := hz_not
          obtain ⟨w₁, hw₁⟩ := exists_pairOutEmb_eq hzb hza.symm hab
          obtain ⟨w₂, hw₂⟩ := exists_pairOutEmb_eq hzb hzd.symm hbd.symm
          obtain ⟨u₂, hu₂⟩ := exists_pairOutEmb_eq hzb hzc.symm hcb
          have hw12 : w₁ ≠ w₂ := fun h => hda.symm (by rw [← hw₁, ← hw₂, h])
          have hw1u2 : w₁ ≠ u₂ := fun h => hca.symm (by rw [← hw₁, ← hu₂, h])
          refine play_move4_S4 hn h hA3 hzb hw12 (mk_mem_boardEdges_iff.mpr hw1u2) ?_ ?_
          · rw [hw₁, hw₂]; ext x; simp [Sym2.eq_swap]
          · simp [embedEdge_mk, hw₁, hu₂]
        -- Case 4: `c ∈ e₂` (`e₂ = s(c, d)` with `d ∉ {a, b, c}` -> `S_3` with `v₁ = b, v₂ = d`)
        · by_cases h_c : c ∈ e₂
          · obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp h_c
            have hcd : c ≠ d := mk_mem_boardEdges_iff.mp he₂_board
            have hda : d ≠ a := fun h => h_a (by simp [h])
            have hdb : d ≠ b := fun h => h_b (by simp [h])
            obtain ⟨w₁, hw₁⟩ := exists_pairOutEmb_eq hdb.symm hab hda.symm
            obtain ⟨w₂, hw₂⟩ := exists_pairOutEmb_eq hdb.symm hcb hcd
            have hw12 : w₁ ≠ w₂ := fun h => hca.symm (by rw [← hw₁, ← hw₂, h])
            refine play_move4_S3 hn h hA3 hdb.symm hw12 (mk_mem_boardEdges_iff.mpr hw12) ?_ ?_
            · rw [hw₁, hw₂]; ext x; simp [Sym2.eq_swap]
            · simp [embedEdge_mk, hw₁, hw₂]
          -- Case 5: `e₂ = s(p, q)` disjoint from `{a, b, c}` (-> `S_3` with `v₁ = b, v₂ = q`)
          · induction e₂ using Sym2.ind with
            | _ p q =>
              have hpq : p ≠ q := mk_mem_boardEdges_iff.mp he₂_board
              have hpa : p ≠ a := fun h => h_a (by simp [h])
              have hqa : q ≠ a := fun h => h_a (by simp [h])
              have hpb : p ≠ b := fun h => h_b (by simp [h])
              have hqb : q ≠ b := fun h => h_b (by simp [h])
              have hpc : p ≠ c := fun h => h_c (by simp [h])
              have hqc : q ≠ c := fun h => h_c (by simp [h])
              obtain ⟨w₁, hw₁⟩ := exists_pairOutEmb_eq hqb.symm hab hqa.symm
              obtain ⟨w₂, hw₂⟩ := exists_pairOutEmb_eq hqb.symm hpb hpq
              obtain ⟨u₂, hu₂⟩ := exists_pairOutEmb_eq hqb.symm hcb hqc.symm
              have hw12 : w₁ ≠ w₂ := fun h => hpa.symm (by rw [← hw₁, ← hw₂, h])
              have hw1u2 : w₁ ≠ u₂ := fun h => hca.symm (by rw [← hw₁, ← hu₂, h])
              refine play_move4_S3 hn h hA3 hqb.symm hw12 (mk_mem_boardEdges_iff.mpr hw1u2) ?_ ?_
              · rw [hw₁, hw₂]; ext x; simp [Sym2.eq_swap]
              · simp [embedEdge_mk, hw₁, hu₂]

/-- Combined Propositions 9 and 10 (`erdos_778.variants.star_succ`). -/
theorem star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :
    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) :=
  ⟨not_aliceWinsStar_succ hn h, not_aliceWinsStar_add_two hn h⟩

end Prop10

/-! ## Section 6: Theorem 2 (`erdos_778.variants.star_density`: Lower Density $\ge 2/3$) -/

section StarDensity

open scoped Classical

/-- Every consecutive triple `{3*j + 3, 3*j + 4, 3*j + 5}` contains at least two wins for Bob. -/
lemma card_bob_wins_triple (j : ℕ) :
    2 ≤ (({3 * j + 3, 3 * j + 4, 3 * j + 5} : Finset ℕ).filter
      (fun n => ¬ AliceWinsStar n)).card := by
  by_cases h0 : AliceWinsStar (3 * j + 3)
  · have hs := star_succ (by omega : 3 ≤ 3 * j + 3) h0
    have hsub : ({3 * j + 4, 3 * j + 5} : Finset ℕ) ⊆
        ({3 * j + 3, 3 * j + 4, 3 * j + 5} : Finset ℕ).filter (fun n => ¬ AliceWinsStar n) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simp, hs.1⟩
      · exact Finset.mem_filter.mpr ⟨by simp, hs.2⟩
    have h2 : ({3 * j + 4, 3 * j + 5} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    exact h2 ▸ Finset.card_le_card hsub
  · by_cases h1 : AliceWinsStar (3 * j + 4)
    · have hs := star_succ (by omega : 3 ≤ 3 * j + 4) h1
      have hsub : ({3 * j + 3, 3 * j + 5} : Finset ℕ) ⊆
          ({3 * j + 3, 3 * j + 4, 3 * j + 5} : Finset ℕ).filter (fun n => ¬ AliceWinsStar n) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by simp, h0⟩
        · exact Finset.mem_filter.mpr ⟨by simp, hs.1⟩
      have h2 : ({3 * j + 3, 3 * j + 5} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      exact h2 ▸ Finset.card_le_card hsub
    · have hsub : ({3 * j + 3, 3 * j + 4} : Finset ℕ) ⊆
          ({3 * j + 3, 3 * j + 4, 3 * j + 5} : Finset ℕ).filter (fun n => ¬ AliceWinsStar n) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by simp, h0⟩
        · exact Finset.mem_filter.mpr ⟨by simp, h1⟩
      have h2 : ({3 * j + 3, 3 * j + 4} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      exact h2 ▸ Finset.card_le_card hsub

/-- Across `k` disjoint consecutive triples below `3*k + 3`, Bob wins at least `2*k` values. -/
lemma card_bob_wins_prefix (k : ℕ) :
    2 * k ≤ ((Finset.range (3 * k + 3)).filter (fun n => ¬ AliceWinsStar n)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let P := (Finset.range (3 * k + 3)).filter (fun n => ¬ AliceWinsStar n)
    let T := ({3 * k + 3, 3 * k + 4, 3 * k + 5} : Finset ℕ).filter (fun n => ¬ AliceWinsStar n)
    have hdisj : Disjoint P T := by
      rw [Finset.disjoint_left]
      intro x hxP hxT
      have hlt : x < 3 * k + 3 := Finset.mem_range.mp (Finset.mem_filter.mp hxP).1
      have hmem := (Finset.mem_filter.mp hxT).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    have hsub : P ∪ T ⊆ (Finset.range (3 * (k + 1) + 3)).filter (fun n => ¬ AliceWinsStar n) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxP | hxT
      · obtain ⟨hr, hw⟩ := Finset.mem_filter.mp hxP
        have hlt := Finset.mem_range.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩
      · obtain ⟨ht, hw⟩ := Finset.mem_filter.mp hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩
    have hT := card_bob_wins_triple k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    dsimp only [P, T] at hcard
    omega

/-- Pointwise partial-density lower bound `(2 * b - 10) / (3 * b)` for `b ≥ 6`. -/
lemma partialDensity_bob_wins_ge {b : ℕ} (hb : 6 ≤ b) :
    (2 : ℝ) / 3 - 10 / (3 * (b : ℝ)) ≤
      partialDensity {n : ℕ | ¬ AliceWinsStar n} Set.univ b := by
  unfold partialDensity
  have hden : ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ) = (b : ℝ) := by
    rw [Set.univ_inter, Set.ncard_eq_toFinset_card']
    simp
  have hnum_eq :
      ((({n : ℕ | ¬ AliceWinsStar n} ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) =
        (((Finset.range b).filter (fun n => ¬ AliceWinsStar n)).card : ℝ) := by
    rw [Set.inter_univ]
    have hfin : ({n : ℕ | ¬ AliceWinsStar n} ∩ Set.Iio b).Finite :=
      (Set.finite_Iio b).inter_of_right _
    have hfinset_eq : hfin.toFinset = (Finset.range b).filter (fun n => ¬ AliceWinsStar n) := by
      ext x
      simp [and_comm]
    rw [Set.ncard_eq_toFinset_card _ hfin, hfinset_eq]
  rw [hden, hnum_eq]
  let k : ℕ := b / 3 - 1
  have hk_le : 3 * k + 3 ≤ b := by omega
  have hsub : (Finset.range (3 * k + 3)).filter (fun n => ¬ AliceWinsStar n) ⊆
      (Finset.range b).filter (fun n => ¬ AliceWinsStar n) :=
    Finset.filter_subset_filter _ (Finset.range_mono hk_le)
  have hcard_nat : 2 * k ≤ ((Finset.range b).filter (fun n => ¬ AliceWinsStar n)).card :=
    (card_bob_wins_prefix k).trans (Finset.card_le_card hsub)
  have hcard_real : (2 * (k : ℝ)) ≤ (((Finset.range b).filter (fun n => ¬ AliceWinsStar n)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hb_le5 : b ≤ 3 * k + 5 := by omega
  have hb_real5 : (b : ℝ) ≤ 3 * (k : ℝ) + 5 := by exact_mod_cast hb_le5
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hcalc : ((2 : ℝ) / 3 - 10 / (3 * (b : ℝ))) * (b : ℝ) = (2 * (b : ℝ) - 10) / 3 := by
    field_simp [hb_ne]
  rw [le_div_iff₀ hb_pos, hcalc]
  linarith

/-- Theorem 2 of Malekshahian–Spiro (`arXiv:2410.18304`, `erdos_778.variants.star_density`). -/
theorem star_density :
    (2 : ℝ) / 3 ≤ lowerDensity {n : ℕ | ¬ AliceWinsStar n} := by
  rw [lowerDensity, Filter.liminf_eq]
  have hbdd : BddAbove {a : ℝ | ∀ᶠ b : ℕ in atTop,
      a ≤ partialDensity {n : ℕ | ¬ AliceWinsStar n} Set.univ b} := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ha
    have hle1 : partialDensity {n : ℕ | ¬ AliceWinsStar n} Set.univ (max B 1) ≤ 1 := by
      unfold partialDensity
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hsub_u : ({n : ℕ | ¬ AliceWinsStar n} ∩ Set.univ) ∩ Set.Iio (max B 1) ⊆
          Set.univ ∩ Set.Iio (max B 1) :=
        Set.inter_subset_inter_left _ Set.inter_subset_right
      exact_mod_cast Set.ncard_le_ncard hsub_u
        ((Set.finite_Iio (max B 1)).inter_of_right _)
    exact (hB (max B 1) (le_max_left B 1)).trans hle1
  apply le_of_forall_lt
  intro c hc
  have hgap : 0 < (2 : ℝ) / 3 - c := sub_pos.mpr hc
  obtain ⟨M, hM⟩ := exists_nat_gt (10 / (3 * ((2 : ℝ) / 3 - c)))
  apply lt_of_lt_of_le (lt_add_of_pos_right c (half_pos hgap))
  apply le_csSup hbdd
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop]
  refine ⟨max 6 (2 * M + 1), fun b hb => ?_⟩
  have hb6 : 6 ≤ b := (le_max_left 6 (2 * M + 1)).trans hb
  have hbM : (2 * (M : ℝ) + 1) ≤ (b : ℝ) := by
    exact_mod_cast ((le_max_right 6 (2 * M + 1)).trans hb)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h10 : 10 / (3 * (b : ℝ)) ≤ ((2 : ℝ) / 3 - c) / 2 := by
    have hM' : 10 < (M : ℝ) * (3 * ((2 : ℝ) / 3 - c)) :=
      (div_lt_iff₀ (by positivity)).mp hM
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpd := partialDensity_bob_wins_ge hb6
  linarith

end StarDensity

end Erdos778Proof
