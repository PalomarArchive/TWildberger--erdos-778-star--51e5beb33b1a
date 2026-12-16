module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Byte-Prefix Audit (`Audit.lean`)

Verifies at elaboration time that:
1. Both `Erdos778.erdos_778.variants.star_succ` and `Erdos778.erdos_778.variants.star_density`
   depend solely on standard Lean axioms inside `{propext, Classical.choice, Quot.sound}`
   (with zero `sorryAx` and zero `Lean.ofReduceBool` / `native_decide` compiler-trust axioms).
2. `Challenge.lean` and `Solution.lean` share identical declaration blocks from `open Filter`
   up through the statement of `erdos_778.variants.star_succ`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Erdos778.erdos_778.variants.star_succ, ``Erdos778.erdos_778.variants.star_density] do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let marker := "theorem erdos_778.variants.star_succ {n : ℕ} (hn : 3 ≤ n) (h : AliceWinsStar n) :\n    ¬ AliceWinsStar (n + 1) ∧ ¬ AliceWinsStar (n + 2) := by"
  let chalTail := (chalSrc.splitOn "open Filter").drop 1
  let solTail := (solSrc.splitOn "open Filter").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn marker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ marker)) then
        throwError "Solution.lean declaration block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `open Filter` block in Challenge.lean and Solution.lean"

#print Set.partialDensity
#print Set.lowerDensity
#print Erdos778.FirstWins
#print Erdos778.AliceWinsStar
#check Erdos778.erdos_778.variants.star_succ
#check Erdos778.erdos_778.variants.star_density
#print axioms Erdos778.erdos_778.variants.star_succ
#print axioms Erdos778.erdos_778.variants.star_density
