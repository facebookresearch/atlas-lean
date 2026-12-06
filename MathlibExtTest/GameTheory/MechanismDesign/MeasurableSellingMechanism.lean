/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MeasurableSellingMechanism
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.NormNum

/-!
# Tests for measurable one-buyer selling mechanisms

A buyer of type `true` values receiving the good at `1`; a buyer of type `false` values
everything at `0`.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign

private def boolValue (v a : Bool) : ℝ := if v && a then 1 else 0

private theorem boolValue_nonneg (v a : Bool) : 0 ≤ boolValue v a := by
  unfold boolValue; split_ifs <;> norm_num

/-- Sell to the type `true` at the price `p`. -/
private noncomputable def sellAt (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    MeasurableSellingMechanism boolValue where
  alloc v := v
  payment v := if v then p else 0
  measurable_alloc := measurable_of_finite _
  measurable_payment := measurable_of_finite _
  dsic x r := by cases x <;> cases r <;> simp [boolValue] <;> linarith
  ir x := by cases x <;> simp [boolValue, hp₁]

/-- Pay every type `1` and allocate nothing. -/
private noncomputable def subsidy : MeasurableSellingMechanism boolValue where
  alloc _ := false
  payment _ := -1
  measurable_alloc := measurable_const
  measurable_payment := measurable_const
  dsic x r := le_rfl
  ir x := by simp [boolValue]

/-- The structure is an instance of the revelation-principle notion of DSIC. -/
example : IsDominantStrategyIncentiveCompatible (Θ := fun _ : Unit => Bool)
    (fun _ x (o : Bool × ℝ) => boolValue x o.1 - o.2)
    (fun b => ((sellAt (1 / 2) (by norm_num) (by norm_num)).alloc (b ()),
      (sellAt (1 / 2) (by norm_num) (by norm_num)).payment (b ()))) :=
  (sellAt (1 / 2) (by norm_num) (by norm_num)).isDominantStrategyIncentiveCompatible

/-- `normalize` accepts a type that does not value everything at zero: at `true` it makes the
buyer of type `false` receive `1/2`. -/
example : ((sellAt (1 / 2) (by norm_num) (by norm_num)).normalize true boolValue_nonneg).payment
    false = -(1 / 2) := by
  norm_num [MeasurableSellingMechanism.normalize, sellAt]

/-- The type `false` values everything at zero, so it pays the least. -/
example (M : MeasurableSellingMechanism boolValue) : M.payment false ≤ M.payment true :=
  M.payment_le_of_zeroValue false (fun a => by simp [boolValue]) true

/-- The subsidy has signed revenue `-1` under a point mass. -/
example : subsidy.expectedRevenue (Measure.dirac true) = -1 := by
  simp [MeasurableSellingMechanism.expectedRevenue, MeasurableSellingMechanism.positiveRevenue,
    MeasurableSellingMechanism.negativeRevenue, subsidy]

/-- Its expected subsidy is finite under a finite law. -/
example : subsidy.negativeRevenue (Measure.dirac true) ≠ ∞ :=
  subsidy.negativeRevenue_ne_top _ false (fun a => by simp [boolValue])

/-- A posted price never pays the buyer, so its two revenues agree. -/
example : (sellAt 1 (by norm_num) le_rfl).expectedRevenue (Measure.dirac true) =
    ((sellAt 1 (by norm_num) le_rfl).positiveRevenue (Measure.dirac true) : EReal) :=
  MeasurableSellingMechanism.expectedRevenue_eq_of_payment_nonneg _ _ fun v => by
    cases v <;> simp [sellAt]

/-- The optimum at the point mass on `true` is `1`: individual rationality caps the payment of
that type at its value, and selling at `1` attains it. -/
theorem optimalRevenue_dirac_true :
    MeasurableSellingMechanism.optimalRevenue boolValue (Measure.dirac true) = 1 := by
  apply le_antisymm
  · refine iSup_le fun M => ?_
    have h := M.ir true
    have hv : boolValue true (M.alloc true) ≤ 1 := by
      unfold boolValue; split_ifs <;> norm_num
    rw [MeasurableSellingMechanism.positiveRevenue, lintegral_dirac, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · calc
      (1 : ℝ≥0∞) = (sellAt 1 (by norm_num) le_rfl).positiveRevenue (Measure.dirac true) := by
        simp [MeasurableSellingMechanism.positiveRevenue, sellAt]
      _ ≤ _ := le_iSup (fun M : MeasurableSellingMechanism boolValue =>
          M.positiveRevenue (Measure.dirac true)) _

/-- So the supremum of signed expected revenues there is `1` as well. -/
example : (⨆ M : MeasurableSellingMechanism boolValue,
    M.expectedRevenue (Measure.dirac true)) = 1 := by
  rw [← MeasurableSellingMechanism.coe_optimalRevenue _ false (fun a => by simp [boolValue])
    boolValue_nonneg false, optimalRevenue_dirac_true]
  rfl
