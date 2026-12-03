/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Alignment.POAGapHeuristic
import Mathlib.Basic.Real.Basic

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
  start_ne_sink := by decide
  start_no_in := by decide
  sink_no_out := by decide
  label := fun _ => 'A'

private instance (u v : Fin 6) : Decidable (branches.graph.Adj u v) := by
  unfold branches
  dsimp only
  infer_instance

open Relation

private theorem shortWalk : RelatesInSteps branches.graph.Adj 0 branches.sink 2 :=
  .head 0 1 _ 1 (by decide) (.single (by decide))

private theorem longWalk : RelatesInSteps branches.graph.Adj 0 branches.sink 4 :=
  .head 0 2 _ 3 (by decide) <| .head 2 3 _ 2 (by decide) <|
    .head 3 4 _ 1 (by decide) (.single (by decide))

private def near (u : Fin 6) : ℕ := if u = 0 then 2 else if u = 1 then 1 else 5 - u.val

private def far (u : Fin 6) : ℕ := if u = 0 then 4 else if u = 1 then 1 else 5 - u.val

private theorem walk_bounds {u v d} (p : RelatesInSteps branches.graph.Adj u v d) :
    near u ≤ near v + d ∧ far v + d ≤ far u := by
  have edge : ∀ a b, branches.graph.Adj a b → near a ≤ near b + 1 ∧ far b + 1 ≤ far a := by
    decide
  induction p with
  | refl => simp
  | tail _ _ _ _ e ih => obtain ⟨_, _⟩ := edge _ _ e; omega

private theorem extrema : dMin branches 0 = 2 ∧ dMax branches 0 = 4 := by
  obtain ⟨lo, hi⟩ := exact_extrema branches shortWalk.reflTransGen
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

-- Truncated subtraction gives zero past the end of the query. If both bounds are violated,
-- the excess above the upper bound is returned, not the deficit below the lower bound.
example : minRemainingIndels branches branches.sink 6 5 1 3 = 0 := by decide
example : minRemainingIndels branches 0 2 5 7 2 = 1 := by decide

-- The sink ignores even deliberately invalid character bounds.
example : minRemainingIndels branches branches.sink 3 5 17 19 = 2 := by decide
example : gapHeuristic branches (K := ℕ) ⟨7, 2, by decide, by decide⟩ branches.sink 5 5 17 19 = 0 :=
  by decide
example : gapHeuristic branches (K := ℕ) ⟨7, 0, by decide, by decide⟩ 0 0 5 1 3 = 0 := by decide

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

private def costs : CostParams ℕ := ⟨7, 2, by decide, by decide⟩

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

-- A nonintegral real gap cost: two missing letters cost one, not two or zero.
private noncomputable def fractional : CostParams ℝ :=
  ⟨3 / 2, 1 / 2, div_nonneg (Nat.cast_nonneg 3) (Nat.cast_nonneg 2),
    div_nonneg zero_le_one (Nat.cast_nonneg 2)⟩

example : gapHeuristic branches fractional 0 0 5 1 3 = 1 := by
  have h : minRemainingIndels branches 0 0 5 1 3 = 2 := by decide
  simp [gapHeuristic, h, fractional]

example : gapHeuristic branches fractional 0 0 5 1 3 ≤ longCompletion.pathCost fractional := by
  apply gapHeuristic_le_pathCost fractional longCompletion
  decide

example (x g : ℝ) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (p : AlignPath branches (@letters 5) (0, 0) (branches.sink, 5)) :
    gapHeuristic branches (⟨x, g, hx, hg⟩ : CostParams ℝ) 0 0 5 1 3 ≤
      p.pathCost ⟨x, g, hx, hg⟩ := by
  simpa [extrema.1, extrema.2] using gapHeuristic_exact_le (⟨x, g, hx, hg⟩ : CostParams ℝ) p

-- Deleting C is optimal; both a greedy A-match and keeping only nongap alternatives lose.
example : GreedyExample.deleteC.deletions = 1 ∧ GreedyExample.deleteC.insertions = 0 ∧
    GreedyExample.deleteC.mismatchCount = 0 ∧
    GreedyExample.deleteC.pathCost GreedyExample.costs = 1 := by decide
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
