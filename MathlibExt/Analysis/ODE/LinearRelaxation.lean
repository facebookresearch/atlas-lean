/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LHopital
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

/-- For a real bounded forward trajectory and a positive constant `p`, if eventually
`f' = p (f - v)` and `v(t) → L`, then `f(t) → L`. Boundedness excludes the growing
homogeneous solution. The upper bound on `|f|` is needed only eventually.
Sources: variation of constants for a scalar linear equation; derived here with l'Hôpital's rule. -/
theorem tendsto_of_bounded_unstable {f v : ℝ → ℝ} {p L M : ℝ} (hp : 0 < p)
    (hb : ∀ᶠ t in atTop, |f t| ≤ M) (hv : Tendsto v atTop (𝓝 L))
    (hf : ∀ᶠ t in atTop, HasDerivAt f (p * (f t - v t)) t) : Tendsto f atTop (𝓝 L) := by
  let g t := Real.exp (-p * t)
  have hg (t : ℝ) : HasDerivAt g (g t * -p) t := by
    simpa [g] using ((hasDerivAt_id t).const_mul (-p)).exp
  have g0 : Tendsto g atTop (𝓝 0) := by
    simpa only [g, Function.comp_def, id_eq] using
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hfg : Tendsto (fun t => g t * f t) atTop (𝓝 0) :=
    g0.zero_smul_isBoundedUnder_le ⟨M, hb⟩
  have df : ∀ᶠ t in atTop, HasDerivAt (fun s => g s * f s) (g t * -p * v t) t := by
    filter_upwards [hf] with t ht
    convert (hg t).mul ht using 1
    ring
  have hne (t : ℝ) : g t * -p ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr hp.ne')
  have hdiv : Tendsto (fun t => g t * -p * v t / (g t * -p)) atTop (𝓝 L) := by
    simpa only [mul_div_cancel_left₀ _ (hne _)] using hv
  have hl := HasDerivAt.lhopital_zero_atTop df (Eventually.of_forall hg)
    (Eventually.of_forall hne) hfg g0 hdiv
  simpa only [mul_div_cancel_left₀ _ (Real.exp_ne_zero _), g] using hl

end LinearRelaxation
