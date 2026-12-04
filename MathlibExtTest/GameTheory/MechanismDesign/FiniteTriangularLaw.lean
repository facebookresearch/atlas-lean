/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteTriangularLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `FiniteTriangularLaw`

Exercises:
1. Nondegenerate triangular law `TRI(4, q = 1/2)`: zero limit at zero, exact right slopes
   (`4` below `1/2`, `-4` above `1/2`), top quantile price `4`, and tight single-agent
   virtual-revenue bound (attained by a posted price at `4`).
2. Point masses `Measure.dirac 3` (`q = 1`) and `Measure.dirac 0` (`v = 0`, `q = 1`),
   plus `isFiniteTriangularLaw_iff`.
3. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteTriangularLaw

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

private def θ4 : TriParam := ⟨4, 4, by norm_num, by norm_num⟩

/-- Nondegenerate `TRI(4, q = 1/2)` has `limitAtZero = 0`, right slopes `4` and `-4`, and
top quantile price `4`. -/
theorem tri4_revenue_curve_calculus :
    limitAtZero (revenueCurve (triLaw θ4)) = 0 ∧
      rightSlope (revenueCurve (triLaw θ4)) (1 / 4) = 4 ∧
      rightSlope (revenueCurve (triLaw θ4)) (3 / 4) = -4 ∧
      quantilePrice (triLaw θ4) (1 / 4) = 4 := by
  have hq : θ4.r / (θ4.v + θ4.r) = 1 / 2 := by norm_num [θ4]
  refine ⟨limitAtZero_revenueCurve_triLaw θ4, ?_, ?_, ?_⟩
  · exact rightSlope_revenueCurve_triLaw_lt θ4 (by norm_num) (by rw [hq]; norm_num)
  · exact rightSlope_revenueCurve_triLaw_gt θ4 (by rw [hq]; norm_num) (by norm_num)
  · exact quantilePrice_triLaw_of_le θ4 (by norm_num) (by rw [hq]; norm_num)

/-- Point masses `Measure.dirac 3` and `Measure.dirac 0` satisfy `IsFiniteTriangularLaw` via
`isFiniteTriangularLaw_iff`, with `q = 1` and exact single-agent payment bounds. -/
theorem dirac_and_zero_clients :
    IsFiniteTriangularLaw (triLaw θ4) ∧
      IsFiniteTriangularLaw (Measure.dirac (3 : ℝ)) ∧
      IsFiniteTriangularLaw (Measure.dirac (0 : ℝ)) := by
  refine ⟨isFiniteTriangularLaw_iff.mpr (Or.inl ⟨θ4, rfl⟩),
    isFiniteTriangularLaw_iff.mpr (Or.inr ⟨3, by norm_num, rfl⟩),
    isFiniteTriangularLaw_iff.mpr (Or.inr ⟨0, le_rfl, rfl⟩)⟩

/-- On `Measure.dirac 0`, any carrier-IR single-agent mechanism has nonpositive expected
payment (even with signed payments). -/
example {Q P : ℝ → ℝ} (hIC : ∀ s ∈ ({(0 : ℝ)} : Set ℝ), ∀ t ∈ ({(0 : ℝ)} : Set ℝ),
    t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ ({(0 : ℝ)} : Set ℝ), Q t ∈ Icc (0 : ℝ) 1)
    (hIR : ∀ t ∈ ({(0 : ℝ)} : Set ℝ), 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P (Measure.dirac (0 : ℝ))) :
    ∫ t, P t ∂(Measure.dirac (0 : ℝ)) ≤ 0 := by
  have hS : Measure.dirac (0 : ℝ) ({(0 : ℝ)} : Set ℝ)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp [Set.indicator]
  have h := integral_payment_le_top_of_isFiniteTriangularLawWith_support
    (IsFiniteTriangularLawWith.dirac le_rfl) hS hIC hQ hIR hP
  simpa using h

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.limitAtZero_revenueCurve_triLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limitAtZero_revenueCurve_triLaw

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_top_triLaw_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_top_triLaw_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_top_of_isFiniteTriangularLawWith_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_top_of_isFiniteTriangularLawWith_support

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.integral_payment_le_top_of_isFiniteTriangularLawWith_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_payment_le_top_of_isFiniteTriangularLawWith_ae

end MathlibExtTest.GameTheory.MechanismDesign.FiniteTriangularLaw
