/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Facts

/-! # The functions `R`, `Q` and the potential: client checks

End to end: the bridge to the library's `R` and `RDeriv`, `R' = x Q'`, Facts 2 and 3 at concrete
points, one step of Lemma 4, the potential bounded by `C* - 2`, and every positive level of `R`
attained. Controls: the logarithm bounds fail at `u = 2` without their hypothesis `u < 1`, a
numeric value of `R(2)` that rules out a wrong value and a reversed order, the boundary point
`x = 1`, where the total formulas give `0` although `Rgap x → ∞` as `x → 1⁺` and `Rgap` has no
derivative at `1`, the derivative of the total expression at the real point `-2` (not a price),
equality in Facts 2 and 3 at `y = x` (so they cannot be strict), no real point at which `R`
vanishes on `(1, ∞)` (so the `y → ∞` forms are limits), and the potential at the endpoint `1` and
across a gap below a lowest price `vₙ = 2`. -/

open MeasureTheory Set Real Filter Topology
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Facts

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (Q_pos strictAntiOn_Q tendsto_Q_atTop)


/-! ### Bridge to the library -/

example : Rgap = AnonymousPricingConstant.R := Rgap_eq_R

example : dRgap = AnonymousPricingConstant.RDeriv := dRgap_eq_RDeriv

example : HasDerivAt Rgap (dRgap 2) 2 ∧ HasDerivAt Q (dRgap 2 / 2) 2 :=
  ⟨hasDerivAt_Rgap (by norm_num), hasDerivAt_Qgap (by norm_num)⟩

/-! ### The domain `u < 1` of the two logarithm bounds -/

example : -log (1 - (1 / 2 : ℝ)) ≤ (1 / 2) / (1 - 1 / 2) := neg_log_one_sub_le (by norm_num)

example : (1 / 2 : ℝ) ≤ -log (1 - 1 / 2) := le_neg_log_one_sub (by norm_num)

/-- Without `u < 1` the upper bound is false: at `u = 2`, `log (1 - 2) = log (-1) = 0`, and
`0 ≤ 2 / (1 - 2) = -2` fails. -/
example : ¬ (-log (1 - (2 : ℝ)) ≤ 2 / (1 - 2)) := by
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.log_neg_eq_log, Real.log_one]; norm_num

/-- Without `u < 1` the lower bound is false: at `u = 2` it would say `2 ≤ 0`. -/
example : ¬ ((2 : ℝ) ≤ -log (1 - 2)) := by
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.log_neg_eq_log, Real.log_one]; norm_num

/-! ### A concrete value and the direction of monotonicity -/

/-- `R(2) = 2 log(4/3)`. -/
theorem Rgap_two : Rgap 2 = 2 * log (4 / 3) := by
  have h : (1 : ℝ) - ((2 : ℝ) ^ 2)⁻¹ = (4 / 3)⁻¹ := by norm_num
  rw [Rgap, h, Real.log_inv]; ring

/-- `1/2 ≤ R(2) ≤ 2/3`, from `1 - 1/t ≤ log t ≤ t - 1` at `t = 4/3`. -/
theorem Rgap_two_mem : 1 / 2 ≤ Rgap 2 ∧ Rgap 2 ≤ 2 / 3 := by
  rw [Rgap_two]
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have e : log (3 / 4 : ℝ) = -log (4 / 3) := by
    rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith

/-- False value: `R(2) ≠ 1`. -/
example : Rgap 2 ≠ 1 := by linarith [Rgap_two_mem.2]

/-- `R` decreases: `R(3) < R(2)`, so the reversed claim `R(2) < R(3)` is false. -/
example : Rgap 3 < Rgap 2 ∧ ¬ Rgap 2 < Rgap 3 := by
  have h : Rgap 3 < Rgap 2 := strictAntiOn_Rgap (by norm_num : (2 : ℝ) ∈ Ioi 1)
    (by norm_num : (3 : ℝ) ∈ Ioi 1) (by norm_num)
  exact ⟨h, fun h' => lt_asymm h h'⟩

/-! ### The boundary `x = 1` and a real point below it -/

/-- At `x = 1` the formulas give `Rgap 1 = 0` and `dRgap 1 = 0` (from `log 0 = 0`, `1/0 = 0`). -/
example : Rgap 1 = 0 ∧ dRgap 1 = 0 := by norm_num [Rgap, dRgap]

/-- Yet `Rgap x → ∞` as `x → 1⁺`, so `Rgap` is not differentiable at `1`. The pricing theorem
`hasDerivAt_Rgap` asserts the derivative for `x > 1`. -/
theorem not_differentiableAt_Rgap_one : ¬ DifferentiableAt ℝ Rgap 1 := by
  intro h
  have hc : Tendsto Rgap (𝓝[>] 1) (𝓝 (Rgap 1)) :=
    h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_Rgap_nhdsGT_one _ hc

/-- At the real point `-2`, which is not a price, the total expression `dRgap` is also the
derivative: `Rgap` is odd and `dRgap` is even, so `Rgap'(-2) = Rgap'(2) = dRgap(2) = dRgap(-2)`. -/
example : HasDerivAt Rgap (dRgap (-2)) (-2) := by
  have hodd : -(Rgap ∘ Neg.neg) = Rgap := by
    funext x; simp only [Pi.neg_apply, Function.comp_apply, Rgap, neg_sq]; ring
  have h2 : HasDerivAt Rgap (dRgap 2) (-(-2 : ℝ)) := by
    rw [neg_neg]; exact hasDerivAt_Rgap (by norm_num)
  have hc := (h2.comp (-2 : ℝ) (hasDerivAt_neg (-2 : ℝ))).neg
  rw [hodd] at hc
  convert hc using 1
  simp only [dRgap, neg_sq]; ring

/-- The derivative there is negative, as at `2`: the opposite sign is false. -/
example : ¬ 0 < dRgap (-2) := by
  have h : dRgap (-2) = dRgap 2 := by simp only [dRgap, neg_sq]
  rw [h]; exact not_lt.2 (dRgap_neg (by norm_num)).le

/-! ### Facts 2 and 3 -/

example : (1 - 1 / 2) * (exp (Rgap 2 - Rgap 3) - 1) ≤ (Rgap 2 - Rgap 3) - (Q 2 - Q 3) :=
  fact_two (by norm_num) (by norm_num)

example : exp (Q 2 - Q 3) - 1 ≤ (exp (Rgap 2 - Rgap 3) - 1) / 2 :=
  fact_three (by norm_num) (by norm_num)

/-- Fact 2 is weak: at `y = x` both sides are `0`, so the strict form fails. -/
example : ¬ ((1 - 1 / 2) * (exp (Rgap 2 - Rgap 2) - 1) < (Rgap 2 - Rgap 2) - (Q 2 - Q 2)) := by
  simp

/-- Fact 3 is weak: at `y = x` both sides are `0`, so the strict form fails. -/
example : ¬ (exp (Q 2 - Q 2) - 1 < (exp (Rgap 2 - Rgap 2) - 1) / 2) := by
  simp

example : (1 - 1 / 2) * (exp (Rgap 2) - 1) ≤ Rgap 2 - Q 2 := fact_two_top (by norm_num)

example : exp (Q 2) - 1 ≤ (exp (Rgap 2) - 1) / 2 := fact_three_top (by norm_num)

/-- The `y → ∞` forms are limits: no real `y > 1` has `R(y) = 0` or `Q(y) = 0`. -/
example : ∀ y, 1 < y → Rgap y ≠ 0 ∧ Q y ≠ 0 := fun _ hy => ⟨(Rgap_pos hy).ne', (Q_pos hy).ne'⟩

/-! ### The potential and Lemma 4 -/

example : exp (-Q 2) * ((Rgap 2 - Rgap 3) - (Q 2 - Q 3)) ≤ potential 2 - potential 3 :=
  step_le_potential (by norm_num) (by norm_num)

example : exp (-Q 2) * (Rgap 2 - Q 2) ≤ potential 2 := base_le_potential (by norm_num)

example : 0 ≤ potential 2 ∧ potential 2 ≤ cStar - 2 := by
  refine ⟨potential_nonneg (by norm_num), ?_⟩
  have := potential_le (y := 2) (by norm_num)
  unfold cStar; linarith

/-- At the endpoint `1` the factor `y - 1` vanishes, so the potential is the full integral
`C* - 2`, whatever the value of the total function `Q` at `1`. -/
example : potential 1 = cStar - 2 := by
  simp [potential, cStar]

/-- Raw evaluation at `1` is not an endpoint probability: it exceeds `1`. -/
example : 1 < exp (-Q 1) := by
  apply Real.one_lt_exp_iff.mpr
  norm_num [AnonymousPricingConstant.Q, Real.li2PowerSeries_one]
  positivity

/-- A gap below a lowest price: for an instance with `vₙ = 2` the source's distribution function of
`W` is `e^{-Q(2)}` on `[1, 2)`. The expectation of `(W - 1) 1{W > y}` is the same at `3/2`
and `2`, but
`e^{-Q(3/2)} ≠ e^{-Q(2)}` and `Φ(3/2) ≠ Φ(2)`: the potential decreases strictly here, by Fact 2
and one step of Lemma 4. -/
example : exp (-Q (3 / 2)) ≠ exp (-Q 2) ∧ potential 2 < potential (3 / 2) := by
  have hq : Q 2 < Q (3 / 2) := strictAntiOn_Q (by norm_num : (3 / 2 : ℝ) ∈ Ioi 1)
    (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num)
  refine ⟨fun h => ?_, ?_⟩
  · have := exp_injective h
    linarith
  · have hr : Rgap 2 < Rgap (3 / 2) := strictAntiOn_Rgap (by norm_num : (3 / 2 : ℝ) ∈ Ioi 1)
      (by norm_num : (2 : ℝ) ∈ Ioi 1) (by norm_num)
    have h2 := fact_two (x := 3 / 2) (y := 2) (by norm_num) (by norm_num)
    have hl : 0 < (1 - 1 / (3 / 2 : ℝ)) * (exp (Rgap (3 / 2) - Rgap 2) - 1) := by
      apply mul_pos (by norm_num)
      linarith [one_lt_exp_iff.2 (show (0 : ℝ) < Rgap (3 / 2) - Rgap 2 by linarith)]
    have hs := step_le_potential (y' := 3 / 2) (y := 2) (by norm_num) (by norm_num)
    have := mul_pos (exp_pos (-Q (3 / 2))) (lt_of_lt_of_le hl h2)
    linarith

example : ∃ y, 1 < y ∧ Rgap y = 1 := exists_Rgap_eq one_pos

example : StrictAntiOn Q (Ioi 1) := strictAntiOn_Q

example : Tendsto Q atTop (𝓝 0) := tendsto_Q_atTop

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.potential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potential_le

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.step_le_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms step_le_potential

end MathlibExtTest.SequentialAnonymousGap.Facts
