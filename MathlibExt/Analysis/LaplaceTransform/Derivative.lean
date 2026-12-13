/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.ExponentialBound

/-!
# Laplace transform of a derivative

For a signal into a complex Banach space with a continuous derivative on the closed positive
ray (a right derivative at zero), assume the signal and its derivative are both bounded there
by `M * Real.exp (a * t)` (so `M ≥ 0` by the bound at zero). For `a < s.re`, both one-sided
Laplace transforms converge, and the transform of the derivative is `s • laplace x s - x 0`.

## References

Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998,
[§7.4, p. 334](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf):
the derivative formula by integration by parts for solutions of finite-dimensional linear systems.
Here the exponential bounds are explicit hypotheses and the signal may take values in any
complex Banach space.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace LaplaceTransform

/-- **Laplace transform of a derivative.** Let `x : ℝ → E` take values in a complex Banach space.
Suppose `x` has derivative `x'` within `[0, ∞)` at each point of that ray (the right derivative
at zero), `x'` is continuous there, and `‖x t‖` and `‖x' t‖` are both bounded by
`M * Real.exp (a * t)` for all `t ≥ 0` (so `M ≥ 0` by the bound at zero). If `a < s.re`, the
one-sided Laplace transforms of `x` and `x'` are absolutely convergent (Bochner integrable after
damping on `(0, ∞)`), and `laplace x' s = s • laplace x s - x 0`.

Source: Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., §7.4, p. 334 (finite-dimensional linear-system case). -/
theorem laplace_deriv_of_norm_le_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (x x' : ℝ → E) (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (x' t) (Ici 0) t)
    (hx' : ContinuousOn x' (Ici 0)) {a M : ℝ}
    (hg : ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (a * t) ∧ ‖x' t‖ ≤ M * Real.exp (a * t))
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent x s ∧ LaplaceConvergent x' s ∧ laplace x' s = s • laplace x s - x 0 := by
  have hM : 0 ≤ M := by
    simpa only [mul_zero, Real.exp_zero, mul_one] using (norm_nonneg (x 0)).trans (hg 0 le_rfl).1
  have hcx : ContinuousOn x (Ici 0) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hconv := laplaceConvergent_of_norm_le_exp x a M
    ((hcx.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hM
    (fun t ht ↦ (hg t ht).1) hs
  have hconv' := laplaceConvergent_of_norm_le_exp x' a M
    ((hx'.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hM
    (fun t ht ↦ (hg t ht).2) hs
  refine ⟨hconv, hconv', ?_⟩
  let k (t : ℝ) := Complex.exp (-s * (t : ℂ))
  have hk (t : ℝ) : HasDerivAt k (k t * (-s)) t := by
    have hcast : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
        (Complex.ofRealCLM.hasDerivAt (x := t))
    simpa only [mul_one] using (hcast.const_mul (-s)).cexp
  have hderiv (t : ℝ) (ht : t ∈ Ioi 0) :
      HasDerivAt (k • x) (k t • x' t - s • (k t • x t)) t := by
    have hxt := (hx t (Ioi_subset_Ici_self ht)).hasDerivAt
      (mem_of_superset (Ioi_mem_nhds ht) Ioi_subset_Ici_self)
    simpa only [mul_comm (k t) (-s), mul_smul, neg_smul, sub_eq_add_neg] using
      (hk t).smul hxt
  have hlim : Tendsto (fun t ↦ k t • x t) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun t : ℝ ↦ M * Real.exp ((a - s.re) * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, id_eq, ← neg_mul, neg_sub, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (sub_pos.mpr hs))).const_mul M
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [k, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      _ ≤ Real.exp (-s.re * t) * (M * Real.exp (a * t)) :=
        mul_le_mul_of_nonneg_left (hg t ht).1 (Real.exp_nonneg _)
      _ = _ := by rw [sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add]; ring
  have hcont₀ : ContinuousWithinAt (fun t ↦ k t • x t) (Ici 0) 0 :=
    (hk 0).continuousAt.continuousWithinAt.smul (hcx 0 self_mem_Ici)
  have hi : IntegrableOn (fun t ↦ k t • x t) (Ioi 0) := hconv
  have hi' : IntegrableOn (fun t ↦ k t • x' t) (Ioi 0) := hconv'
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont₀ hderiv (hi'.sub (hi.smul s)) hlim
  have hsplit : (∫ t in Ioi 0, k t • x' t - s • (k t • x t)) =
      laplace x' s - s • laplace x s := by
    exact (integral_sub hi' (hi.smul s)).trans
      (congrArg (laplace x' s - ·) (hi.integral_smul s))
  have hz : k 0 • x 0 = x 0 := by simp [k]
  rw [hsplit, hz, zero_sub] at hFTC
  calc
    laplace x' s = (laplace x' s - s • laplace x s) + s • laplace x s := (sub_add_cancel ..).symm
    _ = s • laplace x s - x 0 := by rw [hFTC, neg_add_eq_sub]

end LaplaceTransform
