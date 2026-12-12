/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Strict order of positive-density Laplace integrals on the positive half-line -/

@[expose] public section

open MeasureTheory Real Set

namespace Real

/-- The real one-sided Laplace integral is strictly decreasing on its domain of convergence.

Hypothesis: the real density `f` is positive at every positive time.
Domain: the exponentially weighted density is integrable on `(0,∞)` at each frequency compared.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Remark 5; the positive-density
form is derived here. -/
theorem strictAntiOn_laplaceIntegral {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t) :
    StrictAntiOn (fun r : ℝ => ∫ t in Ioi (0 : ℝ), exp (-r * t) * f t)
      {r | IntegrableOn (fun t => exp (-r * t) * f t) (Ioi 0)} := by
  intro r hr s hs hrs
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have : NeZero μ := ⟨by
    intro h
    have he := congrArg (fun ν : Measure ℝ => ν univ) h
    simp [μ] at he⟩
  have hlt : ∀ᵐ t ∂μ, exp (-s * t) * f t < exp (-r * t) * f t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hrs) ht))
      (hf t ht)
  have hle := hlt.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_mono_ae hs hr hle) fun he => ?_
  obtain ⟨t, ht, ht'⟩ := (hlt.and ((integral_eq_iff_of_ae_le hs hr hle).mp he)).exists
  exact ht.ne ht'

/-- Two real frequencies `r,s` at the same nonzero level `q` of a one-sided Laplace integral
are equal. A nonzero value guarantees integrability because the Bochner integral is zero
outside its domain of convergence.

Hypothesis: the density `f` is positive on `(0,∞)`.
Hypothesis: `q ≠ 0`.
Hypothesis: the Laplace integral at `r` equals `q`.
Hypothesis: the Laplace integral at `s` equals `q`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Hypothesis/Definition 4 and Remark 5;
the common nonzero-level formulation is derived here. -/
theorem eq_of_laplaceIntegral_eq_of_ne_zero {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t)
    {r s q : ℝ} (hq : q ≠ 0) (hr : ∫ t in Ioi (0 : ℝ), exp (-r * t) * f t = q)
    (hs : ∫ t in Ioi (0 : ℝ), exp (-s * t) * f t = q) : r = s :=
  (strictAntiOn_laplaceIntegral hf).injOn (Integrable.of_integral_ne_zero (hr ▸ hq))
    (Integrable.of_integral_ne_zero (hs ▸ hq)) (hr.trans hs.symm)

end Real
