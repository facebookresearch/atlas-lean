/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The single-site Langmuir isotherm

At fixed temperature, gas at pressure `P ≥ 0` is in equilibrium with identical, independent,
singly occupied adsorption sites. The affinity `b > 0` is constant with respect to coverage;
`qₘ > 0` is the loading at full occupancy. These are model assumptions. The occupied fraction is
`θ(P) = b * P / (1 + b * P)`, and the loading is `q(P) = qₘ * θ(P)`. Both formulas define total
real functions in Lean; values outside the physical domain have no adsorption interpretation.

For `b > 0` and `P ≥ 0`, coverage increases strictly from `θ(0) = 0`, is positive for `P > 0`,
and stays below `1` at every finite pressure. It tends to `1` at infinity and equals `1 / 2` at
`P = 1 / b`. For `0 ≤ θ < 1`, its inverse is `P = θ / (b * (1 - θ))`. Loading for `qₘ > 0`
increases strictly from zero, stays below `qₘ`, and tends to `qₘ`. The pressure derivatives are
`b / (1 + b * P) ^ 2` and `qₘ * b / (1 + b * P) ^ 2`; the initial slopes are `b` and `qₘ * b`,
so the low-pressure loading is `qₘ * b * P + o(P)`. The algebraic identity
`θ(P) = 1 - 1 / (1 + b * P)` holds whenever `1 + b * P ≠ 0`. For `b ≠ 0`, coverage and loading
are the Michaelis–Menten scalar functions with half-saturation parameter `1 / b` and maxima `1`
and `qₘ`, respectively. This identifies the formulas, not the underlying physical mechanisms.

## Reference

R. Nix, *Surface Science*, §3.3, “Langmuir Isotherm from a Kinetics Consideration”.
-/

@[expose] public section

namespace Domains.Chemistry.Adsorption.LangmuirIsotherm

open Filter Topology MathlibExt.Biology.Dynamics.MichaelisMenten

/-- In the fixed-temperature, single-site Langmuir model, adsorption sites are identical and
independent, each holding at most one molecule. For affinity `0 < b` and pressure `0 ≤ P`, the
occupied fraction is `b * P / (1 + b * P)`. This expression also defines a total real extension,
using Lean's division by zero when `1 + b * P = 0`. -/
noncomputable def langmuirCoverage (b P : ℝ) : ℝ := b * P / (1 + b * P)

/-- In the fixed-temperature, single-site Langmuir model, the amount adsorbed at pressure `0 ≤ P`
with affinity `0 < b` and monolayer capacity `0 < qₘ` is `qₘ * langmuirCoverage b P`. The product
extends to all real inputs, with no physical interpretation required outside this regime. -/
noncomputable def langmuirLoading (qₘ b P : ℝ) : ℝ := qₘ * langmuirCoverage b P

/-- For `b ≠ 0` and every real `P`, coverage equals `mmRate 1 (1 / b) P`. The identity is
algebraic, even at the common zero denominator; `0 < b`, `0 ≤ P` give physical coverage. -/
theorem langmuirCoverage_eq_mmRate {b : ℝ} (hb : b ≠ 0) (P : ℝ) :
    langmuirCoverage b P = mmRate 1 (1 / b) P := by
  unfold langmuirCoverage mmRate
  rw [one_mul, ← mul_div_mul_left P (1 / b + P) hb, mul_add, mul_one_div_cancel hb]

/-- For `b ≠ 0` and all real `qₘ, P`, loading equals `mmRate qₘ (1 / b) P`. The equality of
scalar laws holds for their total extensions; `0 < qₘ`, `0 < b`, and `0 ≤ P` give the loading
its adsorption interpretation. -/
theorem langmuirLoading_eq_mmRate (qₘ : ℝ) {b : ℝ} (hb : b ≠ 0) (P : ℝ) :
    langmuirLoading qₘ b P = mmRate qₘ (1 / b) P := by
  rw [langmuirLoading, langmuirCoverage_eq_mmRate hb, mmRate, mmRate, one_mul, mul_div_assoc]

private theorem denom_pos {b P : ℝ} (hb : 0 < b) (hP : 0 ≤ P) : 0 < 1 + b * P :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb.le hP)

/-- Wherever `1 + b * P ≠ 0`, the real extension of coverage equals `1 - 1 / (1 + b * P)`.
No sign is required; in the physical regime `0 < b`, `0 ≤ P`, the denominator is positive. -/
theorem langmuirCoverage_eq_one_sub {b P : ℝ} (h : 1 + b * P ≠ 0) :
    langmuirCoverage b P = 1 - 1 / (1 + b * P) := by
  rw [langmuirCoverage, div_eq_iff h, sub_mul, one_mul, one_div_mul_cancel h, add_sub_cancel_left]

/-- At `P = 0`, coverage is zero for every real `b`, including every physical affinity `0 < b`. -/
@[simp] theorem langmuirCoverage_zero (b : ℝ) : langmuirCoverage b 0 = 0 := by
  simp [langmuirCoverage]

/-- At `P = 0`, loading is zero for all real `qₘ, b`, in particular for `0 < qₘ`, `0 < b`. -/
@[simp] theorem langmuirLoading_zero (qₘ b : ℝ) : langmuirLoading qₘ b 0 = 0 := by
  simp [langmuirLoading]

private theorem mmRate_mem_Ico {v k p : ℝ} (hv : 0 < v) (hk : 0 < k) (hp : 0 ≤ p) :
    mmRate v k p ∈ Set.Ico 0 v :=
  ⟨(mmRate_nonneg_and_le hv.le hk hp).1, mmRate_lt hv hk hp⟩

/-- For `0 < b` and `0 ≤ P`, the real extension has physical coverage in `[0, 1)`:
coverage is nonnegative and never attains full occupancy at finite pressure. -/
theorem langmuirCoverage_mem_Ico {b P : ℝ} (hb : 0 < b) (hP : 0 ≤ P) :
    langmuirCoverage b P ∈ Set.Ico 0 1 := by
  rw [langmuirCoverage_eq_mmRate hb.ne']
  exact mmRate_mem_Ico one_pos (one_div_pos.mpr hb) hP

/-- At strictly positive physical pressure `0 < P` and affinity `0 < b`, coverage is strictly
positive. The total real formula need not be positive outside these hypotheses. -/
theorem langmuirCoverage_pos {b P : ℝ} (hb : 0 < b) (hP : 0 < P) : 0 < langmuirCoverage b P :=
  div_pos (mul_pos hb hP) (denom_pos hb hP.le)

/-- For `0 < qₘ`, `0 < b`, and `0 ≤ P`, the physical loading lies in `[0, qₘ)`;
these bounds are not asserted for the unrestricted real extension. -/
theorem langmuirLoading_mem_Ico {qₘ b P : ℝ} (hq : 0 < qₘ) (hb : 0 < b) (hP : 0 ≤ P) :
    langmuirLoading qₘ b P ∈ Set.Ico 0 qₘ := by
  rw [langmuirLoading_eq_mmRate qₘ hb.ne']
  exact mmRate_mem_Ico hq (one_div_pos.mpr hb) hP

/-- For affinity `0 < b`, coverage is strictly increasing on the physical pressure interval
`[0, ∞)`, not necessarily on the whole real line. -/
theorem langmuirCoverage_strictMonoOn {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (langmuirCoverage b) (Set.Ici 0) := by
  rw [funext (langmuirCoverage_eq_mmRate hb.ne')]
  exact mmRate_strictMono one_pos (one_div_pos.mpr hb)

/-- For `0 < qₘ` and `0 < b`, loading is strictly increasing on the physical pressure interval
`[0, ∞)`. No global monotonicity of its total real extension is claimed. -/
theorem langmuirLoading_strictMonoOn {qₘ b : ℝ} (hq : 0 < qₘ) (hb : 0 < b) :
    StrictMonoOn (langmuirLoading qₘ b) (Set.Ici 0) := by
  rw [funext (langmuirLoading_eq_mmRate qₘ hb.ne')]
  exact mmRate_strictMono hq (one_div_pos.mpr hb)

/-- For `0 < b`, physical coverage tends to `1` as `P → +∞`. The filter at infinity only sees
nonnegative pressures eventually, so arbitrary values of the real extension at `P < 0` do not
enter this limit. -/
theorem tendsto_langmuirCoverage_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (langmuirCoverage b) atTop (𝓝 1) := by
  rw [funext (langmuirCoverage_eq_mmRate hb.ne')]
  exact tendsto_mmRate 1 (1 / b)

/-- For `0 < b` and any real `qₘ`, loading tends to `qₘ` as `P → +∞`. For `0 < qₘ` this is
physical saturation at monolayer capacity; other signs give only a limit of the extension. -/
theorem tendsto_langmuirLoading_atTop (qₘ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (langmuirLoading qₘ b) atTop (𝓝 qₘ) := by
  rw [funext (langmuirLoading_eq_mmRate qₘ hb.ne')]
  exact tendsto_mmRate qₘ (1 / b)

private theorem coverage_deriv_of_ne {b P : ℝ} (h : 1 + b * P ≠ 0) :
    HasDerivAt (langmuirCoverage b) (b / (1 + b * P) ^ 2) P := by
  have hnum : HasDerivAt (fun p : ℝ ↦ b * p) b P := by
    simpa only [mul_one] using (hasDerivAt_id' P).const_mul b
  apply (hnum.div (hnum.const_add 1) h).congr_deriv
  change (b * (1 + b * P) - b * P * b) / (1 + b * P) ^ 2 = _
  ring

/-- For `0 < b` and `0 ≤ P`, the pressure derivative of coverage is `b / (1 + b * P) ^ 2`.
At the physical endpoint `P = 0`, this is the two-sided derivative of the real extension. -/
theorem hasDerivAt_langmuirCoverage {b P : ℝ} (hb : 0 < b) (hP : 0 ≤ P) :
    HasDerivAt (langmuirCoverage b) (b / (1 + b * P) ^ 2) P :=
  coverage_deriv_of_ne (denom_pos hb hP).ne'

/-- For real `qₘ`, `0 < b`, and `0 ≤ P`, the pressure derivative of loading is
`qₘ * b / (1 + b * P) ^ 2`. Physical capacity has `0 < qₘ`; the real extension needs no sign
on `qₘ` and gives the two-sided derivative also at `P = 0`. -/
theorem hasDerivAt_langmuirLoading (qₘ : ℝ) {b P : ℝ} (hb : 0 < b) (hP : 0 ≤ P) :
    HasDerivAt (langmuirLoading qₘ b) (qₘ * b / (1 + b * P) ^ 2) P := by
  rw [mul_div_assoc]
  exact (hasDerivAt_langmuirCoverage hb hP).const_mul qₘ

/-- At `P = 0`, coverage has pressure derivative `b` for every real `b`. For physical `0 < b`
this is the initial slope; the two-sided derivative concerns the real extension. -/
theorem hasDerivAt_langmuirCoverage_zero (b : ℝ) : HasDerivAt (langmuirCoverage b) b 0 := by
  simpa using coverage_deriv_of_ne (b := b) (P := 0) (by simp)

/-- At `P = 0`, loading has pressure derivative `qₘ * b` for all real `qₘ, b`. For `0 < qₘ`
and `0 < b` this is the physical Henry slope; the two-sided derivative uses the extension. -/
theorem hasDerivAt_langmuirLoading_zero (qₘ b : ℝ) :
    HasDerivAt (langmuirLoading qₘ b) (qₘ * b) 0 :=
  (hasDerivAt_langmuirCoverage_zero b).const_mul qₘ

/-- For all real `qₘ, b`, the error `q(P) - qₘ * b * P` is `o(P)` as `P → 0` in the real
extension. For `0 < qₘ`, `0 < b`, approaching zero through `0 ≤ P` gives Henry's law. -/
theorem langmuirLoading_sub_henry_isLittleO (qₘ b : ℝ) :
    (fun P ↦ langmuirLoading qₘ b P - qₘ * b * P) =o[𝓝 0] (fun P ↦ P) := by
  simpa only [langmuirLoading_zero, sub_zero, smul_eq_mul, mul_comm _ (qₘ * b)] using
    (hasDerivAt_langmuirLoading_zero qₘ b).isLittleO

/-- For `0 < b`, the physical pressure `P = 1 / b` gives coverage exactly `1 / 2`.
The value at a negative pressure for a negative affinity would be purely algebraic. -/
theorem langmuirCoverage_half {b : ℝ} (hb : 0 < b) : langmuirCoverage b (1 / b) = 1 / 2 := by
  rw [langmuirCoverage_eq_mmRate hb.ne']
  exact mmRate_michaelisConstant (one_div_ne_zero hb.ne')

/-- For `0 < b`, `0 ≤ P`, and an occupied fraction `0 ≤ θ < 1`, coverage equals `θ` exactly
when `P = θ / (b * (1 - θ))`. This inverts the physical branch, not the unrestricted real law. -/
theorem langmuirCoverage_eq_iff_pressure {b P θ : ℝ} (hb : 0 < b) (hP : 0 ≤ P)
    (hθ : θ ∈ Set.Ico 0 1) : θ = langmuirCoverage b P ↔ P = θ / (b * (1 - θ)) := by
  rw [langmuirCoverage, eq_div_iff (denom_pos hb hP).ne',
    eq_div_iff (mul_pos hb (sub_pos.mpr hθ.2)).ne']
  constructor <;> intro h <;> linear_combination -h

end Domains.Chemistry.Adsorption.LangmuirIsotherm
