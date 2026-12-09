/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.AdWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for the AdWords model and LP -/

namespace Cslib.Algorithms.Lean.Online.AdWords

open scoped BigOperators

private def twoBids : Instance 2 1 where
  budget := fun _ => 3
  budget_pos := by intro j; norm_num
  bid := fun _ _ => 2
  bid_nonneg := by intro t j; norm_num

private def always : List (Fin 1 → ℝ) → Option (Fin 1) := fun _ => some 0
private def never {b : ℕ} : List (Fin b → ℝ) → Option (Fin b) := fun _ => none
private def two : Fin 1 → ℝ := fun _ => 2

private theorem run_singleton {b : ℕ} (mode : SpendMode)
    (A : List (Fin b → ℝ) → Option (Fin b)) (B : Fin b → ℝ) (row : Fin b → ℝ) :
    run mode A B [row] = Ledger.step ⟨B, 0, []⟩ mode row (A [row]) := by
  simpa only [List.nil_append, run_nil] using run_append_singleton mode A B [] row

private theorem after_first (mode : SpendMode) :
    run mode always twoBids.budget [two] = ⟨fun _ => 1, 2, [some 0]⟩ := by
  have h : two 0 ≤ twoBids.budget 0 := by norm_num [two, twoBids]
  rw [run_singleton, show always [two] = some 0 from rfl,
    Ledger.step_of_accepted _ _ _ _ (Or.inr h)]
  congr 1
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num [twoBids, two, min_def]
  · norm_num [twoBids, two, min_def]

-- On a budget of 3, the first bid pays 2, and the second pays 1 under truncation.
example : run .truncated always twoBids.budget (List.ofFn twoBids.bid) =
    ⟨fun _ => 0, 3, [some 0, some 0]⟩ := by
  rw [show List.ofFn twoBids.bid = [two] ++ [two] by simp [List.ofFn_succ, twoBids]; rfl,
    run_append_singleton, after_first,
    show always ([two] ++ [two]) = some 0 from rfl,
    Ledger.step_of_accepted _ _ _ _ (Or.inl rfl)]
  congr 1
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num [two, min_def]
  · norm_num [two, min_def]

-- With the same proposals, all-or-nothing rejects query 2 and leaves the last unit unspent.
example : run .allOrNothing always twoBids.budget [two, two] = ⟨fun _ => 1, 2, [some 0, none]⟩ := by
  rw [show [two, two] = [two] ++ [two] from rfl, run_append_singleton, after_first,
    show always ([two] ++ [two]) = some 0 from rfl,
    Ledger.step_of_skipped _ _ _ _ (Or.inr ⟨0, rfl, rfl, by norm_num [two]⟩)]
  rfl

-- No rows, no proposals, and no bidders are all legal. An absent proposal does not spend.
example (m : SpendMode) : run m always twoBids.budget [] = ⟨fun _ => 3, 0, []⟩ := by
  rw [run_nil]
  rfl

example (m : SpendMode) : run m never twoBids.budget [two] = ⟨fun _ => 3, 0, [none]⟩ := by
  rw [run_singleton, show never [two] = none from rfl,
    Ledger.step_of_skipped _ _ _ _ (Or.inl rfl)]
  rfl

private def emptyRow : Fin 0 → ℝ := Fin.elim0

example (m : SpendMode) : (run m never emptyRow [emptyRow]).revenue = 0 := by
  rw [run_singleton, show never [emptyRow] = none from rfl,
    Ledger.step_of_skipped _ _ _ _ (Or.inl rfl)]

-- Equality fits in all-or-nothing mode, including a zero bid after the budget is exhausted.
example : (run .allOrNothing always (fun _ => 2) [two, fun _ => 0]).assignments =
    [some 0, some 0] := by
  rw [show [two, (fun _ => 0)] = [two] ++ [fun _ => 0] from rfl,
    run_append_singleton, run_singleton, show always [two] = some 0 from rfl,
    Ledger.step_of_accepted _ _ _ _ (Or.inr (by norm_num [two])),
    show always ([two] ++ [fun _ => 0]) = some 0 from rfl,
    Ledger.step_of_accepted _ _ _ _ (Or.inr (by norm_num [two, min_def]))]
  rfl

private def headMatcher : MatchingLowerBound.OnlineMatcher 2 := ⟨fun _ nbrs => nbrs.head?⟩
private def unitAtOne (j : Fin 2) : ℝ := if j = 1 then 1 else 0

private theorem choose_unit : strategyOfMatcher headMatcher [unitAtOne] = some 1 := by
  have h := strategyOfMatcher_append_singleton headMatcher [] unitAtOne
  simpa [headMatcher, unitAtOne, List.finRange_succ, Option.filter] using h

-- On unit data the positive bidder is chosen; a second positive bid to that bidder will not fit.
-- The other bidder's budget is untouched. This also checks that zero-bid edges are not neighbors.
example :
    let L := run .allOrNothing (strategyOfMatcher headMatcher) (fun _ => 1) [unitAtOne, unitAtOne]
    L.revenue = 1 ∧ L.remaining 0 = 1 ∧ L.remaining 1 = 0 ∧ L.assignments = [some 1, none] := by
  have hnext : strategyOfMatcher headMatcher ([unitAtOne] ++ [unitAtOne]) = some 1 := by
    rw [strategyOfMatcher_append_singleton]
    simp [headMatcher, unitAtOne, List.finRange_succ]
  dsimp only
  rw [show [unitAtOne, unitAtOne] = [unitAtOne] ++ [unitAtOne] from rfl,
    run_append_singleton, run_singleton, choose_unit,
    Ledger.step_of_accepted _ _ _ _ (Or.inr (by norm_num [unitAtOne])), hnext,
    Ledger.step_of_skipped _ _ _ _ (Or.inr ⟨1, rfl, rfl, by norm_num [unitAtOne, min_def]⟩)]
  norm_num [unitAtOne, min_def, Function.update_of_ne]

private def nonneighborMatcher : MatchingLowerBound.OnlineMatcher 2 := ⟨fun _ _ => some 0⟩

example : strategyOfMatcher nonneighborMatcher [unitAtOne] = none := by
  simpa [nonneighborMatcher, unitAtOne, Option.filter] using
    strategyOfMatcher_append_singleton nonneighborMatcher [] unitAtOne

private def firstOnly : List (Fin 1 → ℝ) → Option (Fin 1) :=
  fun rows => if rows.length = 1 then some 0 else none

-- Two different continuations leave the decision on the shared first row unchanged.
-- Both second rows are unassigned, even the offer of a positive payment at the second step.
example :
    (run .truncated firstOnly twoBids.budget [two, fun _ => 0]).assignments = [some 0, none] ∧
    (run .truncated firstOnly twoBids.budget [two, fun _ => 5]).assignments = [some 0, none] := by
  have h (r : Fin 1 → ℝ) :
      (run .truncated firstOnly twoBids.budget ([two] ++ [r])).assignments = [some 0, none] := by
    rw [run_append_singleton, show firstOnly ([two] ++ [r]) = none by simp [firstOnly],
      Ledger.step_of_skipped _ _ _ _ (Or.inl rfl), run_singleton,
      show firstOnly [two] = some 0 by simp [firstOnly],
      Ledger.step_of_accepted _ _ _ _ (Or.inl rfl)]
    rfl
  exact ⟨h (fun _ => 0), h (fun _ => 5)⟩

-- The offline allocation uses 1 and 1/2 of the two queries; the bidder price is one and the
-- query prices are zero. Check every constraint and every slack product by direct calculation.
private noncomputable def fractions (t : Fin 2) (_ : Fin 1) : ℝ := if t = 0 then 1 else 1 / 2

private theorem feasibleFractions : twoBids.PrimalFeasible fractions := by
  refine (Instance.primalFeasible_iff twoBids).2 ⟨?_, ?_, ?_⟩
  · intro t j
    fin_cases t <;> norm_num [fractions]
  · intro j
    norm_num [Fin.sum_univ_two, twoBids, fractions]
  · intro t
    fin_cases t <;> norm_num [Fin.sum_univ_one, fractions]

-- The flattened primal must enforce the budget rows and the query rows separately.
-- Allocating both queries in full fits each query row but overspends the bidder.
example : ¬ twoBids.PrimalFeasible (fun _ _ => 1) := by
  intro h
  have hb := ((Instance.primalFeasible_iff twoBids).mp h).2.1 0
  norm_num [twoBids, Fin.sum_univ_two] at hb

-- Allocating 3/2 of just the first query fits the bidder's budget but not that query row.
example : ¬ twoBids.PrimalFeasible (fun t _ => if t = 0 then 3 / 2 else 0) := by
  intro h
  have hq := ((Instance.primalFeasible_iff twoBids).mp h).2.2 0
  norm_num [Fin.sum_univ_one] at hq

private theorem feasiblePrices : twoBids.DualFeasible (fun _ => 1) (fun _ => 0) := by
  refine (Instance.dualFeasible_iff twoBids).2 ⟨?_, ?_, ?_⟩
  · intro j; norm_num
  · intro t; norm_num
  · intro t j; norm_num [twoBids]

example : twoBids.primalObjective fractions = 3 := by
  rw [Instance.primalObjective_eq_sum]
  norm_num [Fin.sum_univ_two, Fin.sum_univ_one, twoBids, fractions]

private theorem priceValue : twoBids.dualObjective (fun _ => 1) (fun _ => 0) = 3 := by
  rw [Instance.dualObjective_eq_sum]
  norm_num [Fin.sum_univ_one, twoBids]

private theorem zeroSlacks :
    (∀ j, (1 : ℝ) * (twoBids.budget j - ∑ t, twoBids.bid t j * fractions t j) = 0) ∧
    (∀ t, (0 : ℝ) * (1 - ∑ j, fractions t j) = 0) ∧
    (∀ t j, (0 - twoBids.bid t j * (1 - 1)) * fractions t j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; norm_num [Fin.sum_univ_two, twoBids, fractions]
  · intro t; norm_num
  · intro t j; norm_num

-- Positive bid but no assigned fraction leaves a positively priced budget slack and a strict gap.
example : twoBids.primalObjective (fun _ _ => 0) < twoBids.dualObjective (fun _ => 1) (fun _ => 0) ∧
    (1 : ℝ) * (twoBids.budget 0 - ∑ t, twoBids.bid t 0 * 0) ≠ 0 := by
  rw [Instance.primalObjective_eq_sum, priceValue]
  norm_num [twoBids]

-- Both directions of the least-upper-bound property contribute to the exact rational ratio.
example : twoBids.bidRatio = 2 / 3 := by
  apply le_antisymm
  · apply (Instance.bidRatio_le_iff _).mpr
    exact ⟨by norm_num, fun t j => by norm_num [twoBids]⟩
  · have h := ((Instance.bidRatio_le_iff twoBids).mp le_rfl).2 (0 : Fin 2) (0 : Fin 1)
    exact (div_le_iff₀ (twoBids.budget_pos 0)).2 h

private def noQueries : Instance 0 1 :=
  ⟨fun _ => 3, by intro j; norm_num, Fin.elim0, fun t => t.elim0⟩

private def noBidders : Instance 1 0 :=
  ⟨Fin.elim0, fun j => j.elim0, fun _ => Fin.elim0, fun _ j => j.elim0⟩

example : noQueries.bidRatio = 0 ∧ noBidders.bidRatio = 0 := by
  constructor
  · exact le_antisymm ((Instance.bidRatio_le_iff _).mpr ⟨le_rfl, fun t => t.elim0⟩)
      ((Instance.bidRatio_le_iff noQueries).mp le_rfl).1
  · exact le_antisymm ((Instance.bidRatio_le_iff _).mpr ⟨le_rfl, fun _ j => j.elim0⟩)
      ((Instance.bidRatio_le_iff noBidders).mp le_rfl).1

-- Client use: the feasible price certifies the bound on every feasible fractional allocation.
example (x : Fin 2 → Fin 1 → ℝ) (hx : twoBids.PrimalFeasible x) :
    twoBids.primalObjective x ≤ 3 := by
  simpa only [priceValue] using twoBids.primalObjective_le_dualObjective hx feasiblePrices

example : twoBids.primalObjective fractions = twoBids.dualObjective (fun _ => 1) (fun _ => 0) :=
  (twoBids.primalObjective_eq_dualObjective_iff feasibleFractions feasiblePrices).mpr zeroSlacks

end Cslib.Algorithms.Lean.Online.AdWords
