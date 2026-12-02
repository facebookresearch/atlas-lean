/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Alignment.POAGapHeuristic

/-!
# Tests for the minimum remaining gap cost in partial order alignment

The graph has exactly the branches `0 → 1 → 5` and `0 → 2 → 3 → 4 → 5`.
The first spells `A`, the second `AAA`; the sentinel at `5` never spells a fourth letter.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.POAGapHeuristic
namespace Tests

private def branches : POAGraph (Fin 6) Char where
  graph := ⟨fun u v => if u = 0 then v = 1 ∨ v = 2 else if u = 1 then v = 5 else
    v.val = u.val + 1⟩
  acyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 6).symm)
    unfold Digraph.IsTopologicalOrder
    decide
  start := 0
  sink := 5
  sink_no_out := by decide
  label := fun _ => 'A'

private instance (u v : Fin 6) : Decidable (branches.graph.Adj u v) := by
  unfold branches
  dsimp only
  infer_instance

private theorem shortWalk : EdgePath branches.graph 0 branches.sink 2 :=
  .cons (v := 1) (by decide) (.cons (by decide) (.nil _))

private theorem longWalk : EdgePath branches.graph 0 branches.sink 4 :=
  .cons (v := 2) (by decide) <| .cons (v := 3) (by decide) <| .cons (v := 4) (by decide) <|
    .cons (by decide) (.nil _)

private def near (u : Fin 6) : ℕ := if u = 0 then 2 else if u = 1 then 1 else 5 - u.val

private def far (u : Fin 6) : ℕ := if u = 0 then 4 else if u = 1 then 1 else 5 - u.val

private theorem walk_bounds {u v d} (p : EdgePath branches.graph u v d) :
    near u ≤ near v + d ∧ far v + d ≤ far u := by
  have edge : ∀ a b, branches.graph.Adj a b → near a ≤ near b + 1 ∧ far b + 1 ≤ far a := by
    decide
  induction p with
  | nil => simp
  | cons e _ ih => obtain ⟨_, _⟩ := edge _ _ e; omega

private theorem extrema : dMin branches 0 = 2 ∧ dMax branches 0 = 4 := by
  obtain ⟨lo, hi⟩ := exact_extrema branches (reachable_iff_exists_edgePath.mpr ⟨_, shortWalk⟩)
  have low := (walk_bounds lo.1).1
  have high := (walk_bounds hi.1).2
  change 2 ≤ 0 + dMin branches 0 at low
  change 0 + dMax branches 0 ≤ 4 at high
  exact ⟨le_antisymm (lo.2 shortWalk) (by omega), le_antisymm (by omega) (hi.2 longWalk)⟩

-- Longer than both branches, shorter than both, interior, and both inclusive boundaries.
example : minRemainingIndels branches 0 0 5 (dMin branches 0 - 1) (dMax branches 0 - 1) = 2 := by
  rw [extrema.1, extrema.2]; decide
example : minRemainingIndels branches 0 5 5 1 3 = 1 := by decide
example : minRemainingIndels branches 0 3 5 1 3 = 0 := by decide
example : minRemainingIndels branches 0 4 5 1 3 = 0 := by decide
example : minRemainingIndels branches 0 2 5 1 3 = 0 := by decide

-- The sink ignores even deliberately invalid character bounds.
example : minRemainingIndels branches branches.sink 3 5 17 19 = 2 := by decide
example : gapHeuristic branches ⟨7, 2⟩ branches.sink 5 5 17 19 = 0 := by decide
example : gapHeuristic branches ⟨7, 0⟩ 0 0 5 1 3 = 0 := by decide

private def letters {m : ℕ} (_ : Fin m) : Char := 'A'

private def longCompletion : AlignPath branches (@letters 5) (0, 0) (branches.sink, 5) :=
  .cons (.matchLetter (v := 2) (by decide) (by decide) (by decide) rfl) <|
  .cons (.matchLetter (v := 3) (by decide) (by decide) (by decide) rfl) <|
  .cons (.matchLetter (v := 4) (by decide) (by decide) (by decide) rfl) <|
  .cons (.finish (by decide) (by decide)) <| .cons (.insertion (by decide)) <|
  .cons (.insertion (by decide)) (.nil (by decide))

private def emptyQuery : AlignPath branches (@letters 0) (0, 0) (branches.sink, 0) :=
  .cons (.deletion (v := 1) (by decide) (by decide) (by decide)) <|
  .cons (.finish (by decide) (by decide)) (.nil (by decide))

private def wrongLetter : AlignPath branches (fun _ : Fin 1 => 'B') (0, 0) (branches.sink, 1) :=
  .cons (.mismatch (v := 1) (by decide) (by decide) (by decide) (by decide)) <|
  .cons (.finish (by decide) (by decide)) (.nil (by decide))

private def sinkInsert : AlignPath branches (@letters 5) (branches.sink, 3) (branches.sink, 5) :=
  .cons (.insertion (by decide)) <| .cons (.insertion (by decide)) (.nil (by decide))

private def costs : CostParams := ⟨7, 2⟩

example : longCompletion.graphSteps = 3 ∧ longCompletion.insertions = 2 ∧
    longCompletion.deletions = 0 ∧ longCompletion.pathCost costs = 4 := by decide
example : gapHeuristic branches costs 0 0 5 1 3 ≤ longCompletion.pathCost costs := by
  apply gapHeuristic_le_pathCost costs longCompletion
  decide
example : gapHeuristic branches costs 0 0 0 1 3 = emptyQuery.pathCost costs := by decide
example : wrongLetter.mismatchCount = 1 ∧ wrongLetter.indelCount = 0 ∧
    gapHeuristic branches costs 0 0 1 1 3 < wrongLetter.pathCost costs := by decide
example : sinkInsert.graphSteps = 0 ∧ sinkInsert.indelCount = 2 ∧
    gapHeuristic branches costs branches.sink 3 5 17 19 = sinkInsert.pathCost costs := by decide

-- Deleting C is optimal; both a greedy A-match and keeping only nongap alternatives lose.
example : GreedyExample.deleteC.deletions = 1 ∧ GreedyExample.deleteC.insertions = 0 ∧
    GreedyExample.deleteC.mismatchCount = 0 ∧ GreedyExample.deleteC.pathCost GreedyExample.costs = 1 :=
  by decide
example (p : AlignPath GreedyExample.graph GreedyExample.query (0, 0) (9, 2)) :
    GreedyExample.deleteC.pathCost GreedyExample.costs ≤ p.pathCost GreedyExample.costs :=
  GreedyExample.counterexample.2.1 p
example (p : AlignPath GreedyExample.graph GreedyExample.query (1, 1) (9, 2)) :
    1 < (AlignPath.cons GreedyExample.first_match p).pathCost GreedyExample.costs :=
  GreedyExample.counterexample.2.2 p
example {op : Edit} {t : Fin 10 × ℕ}
    (e : AlignStep GreedyExample.graph GreedyExample.query op (0, 0) t)
    (p : AlignPath GreedyExample.graph GreedyExample.query t (9, 2))
    (h : op = .matchLetter ∨ op = .mismatch) :
    1 < (AlignPath.cons e p).pathCost GreedyExample.costs :=
  GreedyExample.no_optimum_without_initial_gap e p h

end Tests
end Cslib.Bioinformatics.Alignment.POAGapHeuristic
