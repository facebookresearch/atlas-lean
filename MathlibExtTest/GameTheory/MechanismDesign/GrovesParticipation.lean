/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GrovesParticipation
import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # A binary public choice with an opponents-only participation fee

Bidder 0 values outcome `false`, and bidder 1 values `true`. Each has three possible values.
Ties go to bidder 0. The explicit table charges the highest other bid to the winner. We check
its equality with the Clarke formula and every unilateral deviation, before and after a fee
equal to the opponent's bid. These small finite sets include ties, strict wins and zero values.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.GrovesParticipation

open MathlibExt.GameTheory.MechanismDesign.VCG

private def wins (x y : Fin 3) : Bool := decide (x < y)

private def utility (i : Bool) (v x y : Fin 3) : ℤ :=
  if wins x y = i then (v.val : ℤ) - (if i then x.val else y.val) else 0

private def shifted (i : Bool) (v x y : Fin 3) : ℤ :=
  utility i v x y - (if i then x.val else y.val)

-- Both players, all nine true profiles, and all three unilateral reports, for each payment rule.
example : ∀ x y s : Fin 3,
    (utility false x s y ≤ utility false x x y ∧ utility true y x s ≤ utility true y x y) ∧
    (shifted false x s y ≤ shifted false x x y ∧ shifted true y x s ≤ shifted true y x y) := by
  decide +kernel

-- An opponents-only fee can make a truthful zero type worse off than opting out.
example : shifted false 0 0 2 = -2 ∧ utility false 0 0 2 = 0 ∧ shifted false 0 0 0 = 0 := by
  decide +kernel

private def valuation (x y : Fin 3) (i : Fin 2) (outcome : Bool) : ℝ :=
  if i = 0 then (if outcome then 0 else x.val) else (if outcome then y.val else 0)

private noncomputable def choose (v : Fin 2 → Bool → ℝ) : Bool :=
  decide (welfare v false < welfare v true)

private lemma choose_valuation (x y : Fin 3) : choose (valuation x y) = wins x y := by
  simp [choose, wins, welfare_fin_two, valuation]

private lemma charge_table (x y : Fin 3) (i : Fin 2) :
    grovesPayment choose clarkePivot (valuation x y) i =
      (if wins x y = decide (i ≠ 0) then (if i = 0 then (y.val : ℝ) else x.val) else 0) := by
  rw [grovesPayment_clarke_bool, choose_valuation]
  fin_cases i <;> cases wins x y <;> simp [welfare_fin_two, valuation]

-- The integer table compares utilities of the actual Clarke mechanism, not a parallel game.
private lemma utility_table (x y v : Fin 3) (i : Fin 2) :
    ((utility (decide (i ≠ 0)) v x y : ℤ) : ℝ) =
      (if wins x y = decide (i ≠ 0) then (v.val : ℝ) else 0) -
        grovesPayment choose clarkePivot (valuation x y) i := by
  rw [charge_table]
  fin_cases i <;> cases h : wins x y <;> simp [utility, h]

-- The fee is the other bidder's reported value at its own preferred alternative. In contrast
-- to a constant offset, changing the other bidder's report can change this fee.
private def fee (i : Fin 2) (v : Fin 2 → Bool → ℝ) : ℝ :=
  if i = 0 then v 1 true else v 0 false

private lemma fee_independent : IndependentOfOwn fee := by
  intro i v w
  fin_cases i <;> simp [fee, Function.update]

private lemma choose_max (v : Fin 2 → Bool → ℝ) (a : Bool) :
    welfare v a ≤ welfare v (choose v) := by
  by_cases h : welfare v false < welfare v true
  · cases a <;> simp [choose, h, h.le]
  · cases a <;> simp [choose, h, le_of_not_gt h]

example : IsIncentiveCompatible choose (fun v i ↦ grovesPayment choose clarkePivot v i + fee i v) :=
  (isIncentiveCompatible_add_iff _ _ fee_independent).2 (isIncentiveCompatible_clarke choose_max)

-- Each shifted integer entry, including those reached by lying, is the actual net utility at
-- the specified true value and report profile in the shifted direct mechanism.
private lemma shifted_table (x y v : Fin 3) (i : Fin 2) :
    ((shifted (decide (i ≠ 0)) v x y : ℤ) : ℝ) =
      (if choose (valuation x y) = decide (i ≠ 0) then (v.val : ℝ) else 0) -
        (grovesPayment choose clarkePivot (valuation x y) i + fee i (valuation x y)) := by
  rw [choose_valuation, shifted, Int.cast_sub, utility_table]
  fin_cases i <;> simp [fee, valuation, sub_add_eq_sub_sub]

-- At reports (0,2), Clarke alone gives bidder 0 zero utility. The shifted rule gives −2.
example : valuation 0 2 0 (choose (valuation 0 2)) -
    (grovesPayment choose clarkePivot (valuation 0 2) 0 + fee 0 (valuation 0 2)) = -2 := by
  have h := shifted_table 0 2 0 0
  have hs : shifted false 0 0 2 = -2 := by decide +kernel
  norm_num [choose_valuation, valuation, wins, hs] at h ⊢
  exact h.symm

-- The shifted pivot is 4, but total welfare is only 2. The participation test therefore fails.
example : ¬ 0 ≤ valuation 0 2 0 (choose (valuation 0 2)) -
    grovesPayment choose (fun i v ↦ clarkePivot i v + fee i v) (valuation 0 2) 0 := by
  rw [groves_utility_nonneg_iff, choose_valuation]
  norm_num [wins, fee, valuation, welfare_fin_two, clarkePivot, othersWelfare, Fintype.univ_bool,
    Finset.sup'_insert, Finset.univ_fin2]

end MathlibExtTest.GameTheory.MechanismDesign.GrovesParticipation
