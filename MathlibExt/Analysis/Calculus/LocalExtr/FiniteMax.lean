/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The derivative of a finite maximum at a local maximum

If `fmax` is the pointwise maximum of a family of functions `f i` (attained at every point), each
`C¹` at `x`, and `x` is a local maximum of `fmax`, then `fmax` is differentiable at `x` with derivative `0`.

## Main declarations

* `IsLocalMax.hasDerivAt_zero_of_eq_max`
-/

@[expose] public section

open Filter Asymptotics

namespace IsLocalMax

/-- If `fmax t = f i t` for some `i` and `f i ≤ fmax` for all `i`, each `f i` is `C¹` at `x`, and `x` is
a local maximum of `fmax`, then `HasDerivAt fmax 0 x`. -/
theorem hasDerivAt_zero_of_eq_max
    {ι : Type*}
    (f : ι → ℝ → ℝ) (fmax : ℝ → ℝ) (x : ℝ)
    (hmax_eq : ∀ t, ∃ i, fmax t = f i t)
    (hle : ∀ i t, f i t ≤ fmax t)
    (hsmooth : ∀ i, ContDiffAt ℝ 1 (f i) x)
    (hx : IsLocalMax fmax x) :
    HasDerivAt fmax 0 x := by
  obtain ⟨i, hi⟩ := hmax_eq x
  have hfi : IsLocalMax (f i) x := by
    filter_upwards [hx] with y hy
    calc
      f i y ≤ fmax y := hle i y
      _ ≤ fmax x := hy
      _ = f i x := hi
  have hdiffi : DifferentiableAt ℝ (f i) x :=
    (hsmooth i).differentiableAt (by norm_num)
  have hderiv : deriv (f i) x = 0 :=
    IsLocalExtr.deriv_eq_zero (Or.inr hfi)
  have hfzero : HasDerivAt (f i) 0 x := by
    simpa [hderiv] using hdiffi.hasDerivAt
  have ho :
      (fun y : ℝ => f i y - f i x) =o[nhds x]
        (fun y : ℝ => y - x) := by
    simpa using hfzero.isLittleO
  have hdom :
      Asymptotics.IsBigOWith 1 (nhds x)
        (fun y : ℝ => fmax y - fmax x)
        (fun y : ℝ => f i y - f i x) := by
    rw [Asymptotics.isBigOWith_iff]
    filter_upwards [hx] with y hy
    have hiy : f i y ≤ f i x := by
      calc
        f i y ≤ fmax y := hle i y
        _ ≤ fmax x := hy
        _ = f i x := hi
    simp only [one_mul, Real.norm_eq_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    rw [abs_of_nonpos (sub_nonpos.mpr hiy)]
    linarith [hle i y]
  have hFo :
      (fun y : ℝ => fmax y - fmax x) =o[nhds x]
        (fun y : ℝ => y - x) := by
    exact hdom.isBigO.trans_isLittleO ho
  apply hasFDerivAt_iff_isLittleO.mpr
  simpa using hFo

end IsLocalMax
