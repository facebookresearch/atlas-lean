/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # A stable first-order filter with vanishing input -/

@[expose] public section

open Filter Set
open scoped Topology

namespace LinearRelaxation

/-- In a real normed space, if `d > 0`, `v(t) → 0`, and `f' = v - d • f` for all
sufficiently large real times, then `f(t) → 0`. No global bound on `f` or its input is assumed.
Sources: variation of constants for a scalar damping coefficient; cf. E. D. Sontag,
*Mathematical Control Theory*, 2nd ed., Appendix C.4. -/
theorem tendsto_zero_of_input_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : 0 < d) {f v : ℝ → E} (hv : Tendsto v atTop (𝓝 0))
    (hf : ∀ᶠ t in atTop, HasDerivAt f (v t - d • f t) t) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hv ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((hv (d * (ε / 2)) (by positivity)).and hf)
  let C := Real.exp (d * T) * ‖f T‖
  have hsmall : Tendsto (fun t : ℝ => Real.exp (-d * t) * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, zero_mul] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))).mul_const C
  filter_upwards [eventually_ge_atTop T,
    hsmall.eventually_lt_const (by linarith : 0 < ε / 2)] with t ht hs
  let F (s : ℝ) := Real.exp (d * s) • f s
  let B (s : ℝ) := C + Real.exp (d * s) * (ε / 2)
  have he (s : ℝ) : HasDerivAt (fun q => Real.exp (d * q)) (Real.exp (d * s) * d) s := by
    simpa using ((hasDerivAt_id s).const_mul d).exp
  have hF (s : ℝ) (h : T ≤ s) : HasDerivAt F (Real.exp (d * s) • v s) s := by
    convert (he s).smul (hT s h).2 using 1
    module
  have hB (s : ℝ) : HasDerivAt B (Real.exp (d * s) * d * (ε / 2)) s :=
    ((he s).mul_const _).const_add _
  have hbound : ‖F t‖ ≤ B t := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s => Real.exp (d * s) • v s)
      (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hF s hs.1).hasDerivWithinAt) _ hB _ (right_mem_Icc.mpr ht)
    · simp only [F, B, C, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact le_add_of_nonneg_right (by positivity)
    · intro s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa using (hT s hs.1).1.le) (Real.exp_pos _).le
  simp only [F, B, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hbound
  have hneg : Real.exp (-d * t) = (Real.exp (d * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [hneg, inv_mul_eq_div] at hs
  rw [div_lt_iff₀ (Real.exp_pos _)] at hs
  rw [dist_zero_right]
  apply (mul_lt_mul_iff_right₀ (Real.exp_pos (d * t))).mp
  nlinarith only [hs, hbound]

end LinearRelaxation
