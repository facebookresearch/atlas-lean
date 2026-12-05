/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The 3,500 kcal per pound energy-balance estimate

This model converts cumulative energy balance to a signed change in estimated body weight.
The rate is intake minus expenditure in kcal/day. Integrating over days gives kcal; dividing
by the model coefficient of 3,500 kcal/lb gives pounds. The coefficient is motivated by an
adipose-tissue estimate, not an identity for the composition of lost or gained body weight.
Holding the net rate fixed is a separate assumption. The resulting straight line need not
remain nonnegative: its extrapolation is a property of the estimate, not a physiological law.

## References

* K. D. Hall, “What is the required energy deficit per unit weight loss?”, *International
  Journal of Obesity* 32 (2008), 573–576, abstract and introduction.
  https://doi.org/10.1038/sj.ijo.0803720
* K. D. Hall and C. C. Chow, “Why is the 3500 kcal per pound weight loss rule wrong?”,
  *International Journal of Obesity* 37 (2013), discussion of initial versus cumulative balance.
  https://doi.org/10.1038/ijo.2013.112
-/

open Filter MeasureTheory Set
open scoped NNReal

namespace Domains.Biology.Biochemistry.StaticEnergyBalance

/-- **The 3,500 kcal per pound estimate.** Starting from `initialLb` pounds, the estimate after
`days` days is `weightLb` pounds when the net rate is integrable and its integral from day zero,
divided by 3,500 kcal/lb, equals the change from `initialLb`. The nonnegative rates `intake` and
`expenditure` are in kcal/day; a deficit has negative sign. The output is not clipped at zero. -/
@[expose] public def IsWeightEstimate (initialLb : ℝ≥0) (intake expenditure : ℝ → ℝ≥0)
    (days : ℝ≥0) (weightLb : ℝ) : Prop :=
  IntervalIntegrable (fun s ↦ (intake s : ℝ) - expenditure s) volume 0 days ∧
    weightLb = initialLb + (∫ s in (0 : ℝ)..days, ((intake s : ℝ) - expenditure s)) / 3500

/-- **Constant net energy balance.** If intake minus expenditure is `b` kcal/day from day zero
through `days`, the model gives exactly `initialLb + b * days / 3500` pounds. The two rates may
vary individually. -/
public theorem isWeightEstimate_iff_of_const_balance {initialLb days : ℝ≥0}
    {intake expenditure : ℝ → ℝ≥0} {b weightLb : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) days, (intake s : ℝ) - expenditure s = b) :
    IsWeightEstimate initialLb intake expenditure days weightLb ↔
      weightLb = initialLb + b * days / 3500 := by
  have hclosed : EqOn (fun s ↦ (intake s : ℝ) - expenditure s) (fun _ ↦ b) (uIcc 0 days) := by
    intro s hs
    exact h s (uIcc_of_le days.coe_nonneg ▸ hs)
  have hi : IntervalIntegrable (fun s ↦ (intake s : ℝ) - expenditure s) volume 0 days :=
    (intervalIntegrable_congr (hclosed.mono uIoc_subset_uIcc)).2 intervalIntegrable_const
  simp only [IsWeightEstimate, hi, true_and, intervalIntegral.integral_congr hclosed,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (days : ℝ) b]

/-- **No plateau under a fixed deficit.** If the net rate equals a constant `b < 0` on all
nonnegative days, every trajectory given by the estimate tends to negative infinity as elapsed
time tends to infinity. This is the static model's extrapolation. -/
public theorem tendsto_atBot_of_negative_balance {initialLb : ℝ≥0}
    {intake expenditure : ℝ → ℝ≥0} {b : ℝ} {weightLb : ℝ≥0 → ℝ}
    (hb : b < 0) (h : ∀ s : ℝ, 0 ≤ s → (intake s : ℝ) - expenditure s = b)
    (hw : ∀ t, IsWeightEstimate initialLb intake expenditure t (weightLb t)) :
    Tendsto weightLb atTop atBot := by
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hline := (ht.const_mul_atTop_of_neg hb).atBot_div_const (show (0 : ℝ) < 3500 by norm_num)
  apply (tendsto_atBot_add_const_left _ (initialLb : ℝ) hline).congr
  intro t
  exact ((isWeightEstimate_iff_of_const_balance (fun s hs ↦ h s hs.1)).1 (hw t)).symm

end Domains.Biology.Biochemistry.StaticEnergyBalance
