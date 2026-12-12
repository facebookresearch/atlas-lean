/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib
import MathlibExt.Geometry.FaryMilnor

open Complex Set
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open MathlibExt.Geometry.FaryMilnor

-- The theorem applies to any smooth knot of total curvature at most `4π`.
example {r : ℝ → Space} (hr : IsSmoothKnot r) (hK : totalCurvature r ≤ 4 * Real.pi) :
    IsUnknotted r :=
  fary_milnor_total_curvature hr hK

private theorem hasDerivAt_standardCircle (t : ℝ) :
    HasDerivAt standardCircle (WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0]) t := by
  have hpi : HasDerivAt (fun t : ℝ => ![Real.cos t, Real.sin t, 0])
      ![-Real.sin t, Real.cos t, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
    · simpa using hasDerivAt_const t (0 : ℝ)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

private theorem contDiff_standardCircle : ContDiff ℝ 1 standardCircle := by
  have : ContDiff ℝ 1 (fun t : ℝ => ![Real.cos t, Real.sin t, 0]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp this

private theorem periodic_standardCircle : Function.Periodic standardCircle period := fun t => by
  simp [standardCircle, period, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem deriv_standardCircle_ne (t : ℝ) : deriv standardCircle t ≠ 0 := by
  rw [(hasDerivAt_standardCircle t).deriv]
  intro h
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  simp at h0 h1
  have := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at this
  norm_num at this

private theorem injOn_standardCircle : InjOn standardCircle (Ico 0 period) := by
  intro s hs t ht hst
  have h0 := congrArg (fun v : Space => v 0) hst
  have h1 := congrArg (fun v : Space => v 1) hst
  simp [standardCircle] at h0 h1
  have hexp : exp (s * I) = exp (t * I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin,
      ← ofReal_sin, h0, h1]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hre : s = t + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hpi := Real.pi_pos
  simp only [period] at hs ht
  have h1 : (n : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith [hs.1, ht.2]
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  simpa [hn0] using hre

-- The standard circle is `C¹`-isotopic to itself, and isotopy composes and reverses.
example : C1Isotopic standardCircle standardCircle :=
  C1Isotopic.refl contDiff_standardCircle periodic_standardCircle deriv_standardCircle_ne
    injOn_standardCircle

example {r₀ r₁ r₂ : ℝ → Space} (h₀₁ : C1Isotopic r₀ r₁) (h₁₂ : C1Isotopic r₁ r₂) :
    C1Isotopic r₂ r₀ :=
  (h₀₁.trans h₁₂).symm

-- The unit sphere of `ℝ³` has area `4π`.
example : sphereMeasure univ = ENNReal.ofReal (4 * Real.pi) :=
  sphereMeasure_univ

-- The height in the direction `0` is constant, so it has no strict local maximum.
example (r : ℝ → Space) : maxCount r 0 = 0 := by
  rw [maxCount, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro t ⟨-, ht⟩
  have := ht.exists
  obtain ⟨s, hs⟩ := this
  simp [height] at hs
