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
   (`4` below `1/2`, `-4` above `1/2`) and top quantile price `4`.
2. The breakpoint at a law with `q ≠ 1/2`: for `TRI(1, 3/4)` (`θ.v = 1`, `θ.r = 3`) the slope at
   `5/8` is `1`, not `-3`, and at `7/8` it is `-3`.
3. On `TRI(4, 1/2)`: the top atom (`P[V ≥ 4] = P[V = 4] = 1/2`, `P[V > 4] = 0`), and the
   posted price `4`, whose expected payment `2` equals the bound `4 * (1/2) * Q 4 = 2` of both the
   carrier and the almost-everywhere forms.
4. Membership of `TRI(4, 1/2)`, `Measure.dirac 3` and `Measure.dirac 0` via
   `isFiniteTriangularLaw_iff`.
5. `Measure.dirac 0`: the bound `0` for every carrier mechanism, a subsidy of `1` with expected
   payment `-1` that meets the hypotheses, and a charge of `1` that violates individual
   rationality.
6. `#guard_msgs` axiom checks confirming `[propext, Classical.choice, Quot.sound]`.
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

private def θ13 : TriParam := ⟨1, 3, by norm_num, by norm_num⟩

/-- At `TRI(1, 3/4)` the breakpoint is `q = 3 / (1 + 3) = 3/4`, not `1/2`: the slope is `θ.v = 1`
at `5/8 ∈ (1/2, 3/4)` and `-θ.r = -3` at `7/8`, and the quantile price at `5/8` is the top value. -/
theorem tri13_breakpoint :
    rightSlope (revenueCurve (triLaw θ13)) (5 / 8) = 1 ∧
      rightSlope (revenueCurve (triLaw θ13)) (7 / 8) = -3 ∧
      quantilePrice (triLaw θ13) (5 / 8) = 1 := by
  have hq : θ13.r / (θ13.v + θ13.r) = 3 / 4 := by norm_num [θ13]
  refine ⟨?_, ?_, ?_⟩
  · exact rightSlope_revenueCurve_triLaw_lt θ13 (by norm_num) (by rw [hq]; norm_num)
  · exact rightSlope_revenueCurve_triLaw_gt θ13 (by rw [hq]; norm_num) (by norm_num)
  · exact quantilePrice_triLaw_of_le θ13 (by norm_num) (by rw [hq]; norm_num)

/-- The breakpoint `3/4` is the probability mass of the top value, not just an algebraic ratio. -/
example : (triLaw θ13).real {1} = 3 / 4 := by
  calc
    (triLaw θ13).real {1} = θ13.r / (θ13.v + θ13.r) :=
      (IsFiniteTriangularLawWith.tri θ13).real_singleton_top
    _ = 3 / 4 := by norm_num [θ13]

/-- A breakpoint at `1/2` would give the slope `-3` at `5/8`; it is `1`. -/
example : rightSlope (revenueCurve (triLaw θ13)) (5 / 8) ≠ -3 := by
  rw [tri13_breakpoint.1]; norm_num

/-- `TRI(4, 1/2)` and the point masses `Measure.dirac 3` and `Measure.dirac 0` satisfy
`IsFiniteTriangularLaw`, via `isFiniteTriangularLaw_iff`. -/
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

/-- The top atom of `TRI(4, 1/2)`: `P[V ≥ 4] = P[V = 4] = 1/2` and `P[V > 4] = 0`. -/
theorem tri4_top_atom :
    (triLaw θ4).real (Ici 4) = 1 / 2 ∧ (triLaw θ4).real {4} = 1 / 2 ∧
      triLaw θ4 (Ioi 4) = 0 := by
  have h := IsFiniteTriangularLawWith.tri θ4
  have hv : θ4.v = 4 := rfl
  have hq : θ4.r / (4 + θ4.r) = 1 / 2 := by norm_num [θ4]
  refine ⟨?_, ?_, ?_⟩
  · have := h.real_Ici_top; rw [hv, hq] at this; exact this
  · have := h.real_singleton_top; rw [hv, hq] at this; exact this
  · have := h.measure_Ioi_top; rw [hv] at this; exact this

/-- The atom is not counted strictly above `4`: `P[V > 4] = 0 ≠ 1/2 = P[V ≥ 4]`. -/
example : triLaw θ4 (Ioi 4) ≠ ENNReal.ofReal (1 / 2) := by
  rw [tri4_top_atom.2.2]; norm_num

/-- Allocation of the posted price `4`: the buyer gets the item exactly when `t ≥ 4`. -/
private noncomputable def post4Q : ℝ → ℝ := (Ici (4 : ℝ)).indicator fun _ => 1

/-- Payment of the posted price `4`: `4` when the buyer gets the item, `0` otherwise. -/
private noncomputable def post4P : ℝ → ℝ := (Ici (4 : ℝ)).indicator fun _ => 4

private theorem post4_ic (s t : ℝ) : t * post4Q s - post4P s ≤ truthfulUtility post4Q post4P t := by
  unfold truthfulUtility post4Q post4P
  simp only [Set.indicator_apply, Set.mem_Ici]
  split_ifs <;> linarith

private theorem post4_ir (t : ℝ) : 0 ≤ truthfulUtility post4Q post4P t := by
  unfold truthfulUtility post4Q post4P
  simp only [Set.indicator_apply, Set.mem_Ici]
  split_ifs <;> linarith

private theorem post4_mem (t : ℝ) : post4Q t ∈ Icc (0 : ℝ) 1 := by
  unfold post4Q
  by_cases ht : (4 : ℝ) ≤ t <;> simp [Set.indicator, ht]

private theorem post4_integrable : Integrable post4P (triLaw θ4) :=
  (integrable_const (4 : ℝ)).indicator measurableSet_Ici

/-- The posted price `4` on `TRI(4, 1/2)` has expected payment `4 * P[V ≥ 4] = 2`. -/
theorem post4_payment : ∫ t, post4P t ∂(triLaw θ4) = 2 := by
  unfold post4P
  rw [integral_indicator_const _ measurableSet_Ici, tri4_top_atom.1, smul_eq_mul]
  norm_num

/-- The carrier bound, applied with carrier `univ` to the posted price `4` on `TRI(4, 1/2)`, gives
`4 * (1/2) * Q 4 = 2`, the expected payment: the bound is attained. -/
example : ∫ t, post4P t ∂(triLaw θ4) ≤ 2 ∧ ∫ t, post4P t ∂(triLaw θ4) = 2 := by
  have h := integral_payment_le_top_triLaw_support θ4 (S := univ) (by simp)
    (fun s _ t _ => post4_ic s t) (fun t _ => post4_mem t) (fun t _ => post4_ir t)
    post4_integrable
  have hb : θ4.v * (θ4.r / (θ4.v + θ4.r)) * post4Q θ4.v = 2 := by
    norm_num [θ4, post4Q, Set.indicator]
  exact ⟨hb ▸ h, post4_payment⟩

/-- The almost-everywhere bound, through `IsFiniteTriangularLawWith.tri`, gives the same `2`. -/
example : ∫ t, post4P t ∂(triLaw θ4) ≤ 4 * (1 / 2) * post4Q 4 := by
  have h := integral_payment_le_top_of_isFiniteTriangularLawWith_ae
    (IsFiniteTriangularLawWith.tri θ4) (Q := post4Q) (P := post4P)
    (ae_of_all _ fun t s _ => post4_ic s t) (ae_of_all _ post4_mem) (ae_of_all _ post4_ir)
    post4_integrable
  have hv : θ4.v = 4 := rfl
  have hq : θ4.r / (4 + θ4.r) = 1 / 2 := by norm_num [θ4]
  rwa [hv, hq] at h

/-- A wrong value: the expected payment of the posted price `4` is not `4 * Q 4 = 4`. -/
example : ∫ t, post4P t ∂(triLaw θ4) ≠ 4 := by
  rw [post4_payment]; norm_num

/-- On `Measure.dirac 0`, a subsidy of `1` (`Q = 0`, `P = -1`) meets the hypotheses, with utility
`1`, and has expected payment `-1`, strictly below the bound `0`: payments may be negative. -/
example :
    ∫ t, (fun _ : ℝ => (-1 : ℝ)) t ∂(Measure.dirac (0 : ℝ)) ≤ 0 * 1 * (fun _ : ℝ => (0 : ℝ)) 0 ∧
      ∫ t, (fun _ : ℝ => (-1 : ℝ)) t ∂(Measure.dirac (0 : ℝ)) = -1 := by
  refine ⟨integral_payment_le_top_of_isFiniteTriangularLawWith_support
    (IsFiniteTriangularLawWith.dirac le_rfl) (S := univ) (Q := fun _ => 0) (P := fun _ => -1)
    (by simp)
    (fun s _ t _ => by simp [truthfulUtility]) (fun t _ => by simp)
    (fun t _ => by simp [truthfulUtility]) (integrable_const _), by simp⟩

/-- A charge of `1` at value `0` (`Q = 0`, `P = 1`) violates individual rationality at `0`, so the
bound does not apply to it. -/
example : ¬ 0 ≤ truthfulUtility (fun _ => 0) (fun _ => 1) 0 := by
  simp [truthfulUtility]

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
