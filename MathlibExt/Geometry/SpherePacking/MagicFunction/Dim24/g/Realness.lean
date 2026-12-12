/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MainTheorem.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Bhavik Mehta, Gareth Ma

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/
module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.Basic
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.SpecialValues

/-!
# Normalisation and real-valuedness of the 24-dimensional magic function

We prove that the magic function `f₂₄` of [CKMRV, §4] satisfies `f₂₄ 0 = 𝓕 f₂₄ 0 = 1` and that
`f₂₄` and its Fourier transform `𝓕 f₂₄` are real-valued. Realness follows from the fact that the
radial profiles `a₂₄'` and `b₂₄'` of the eigenfunctions are purely imaginary on `(0, ∞)`
[CKMRV, pp. 7, 10] and that the coefficients of `f₂₄` are purely imaginary.

## Main statements

* `f₂₄_zero`, `fourier_f₂₄_zero`: `f₂₄ 0 = 1` and `𝓕 f₂₄ 0 = 1`.
* `f₂₄_real`, `fourier_f₂₄_real`: `f₂₄` and `𝓕 f₂₄` take real values.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 4.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform SchwartzMap
open Complex Real SchwartzMap b.RealIntegrals

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-- [CKMRV, §4] The magic function takes the value $1$ at the origin: $f_{24}(0) = 1$. -/
public theorem f₂₄_zero : f₂₄ 0 = 1 := f₂₄_zero_of a₂₄_zero

/-- [CKMRV, §4] The Fourier transform of the magic function takes the value $1$ at the origin:
$(\mathcal{F} f_{24})(0) = 1$. -/
public theorem fourier_f₂₄_zero : 𝓕 f₂₄ 0 = 1 := fourier_f₂₄_zero_of a₂₄_zero

/-- The coefficient `-(πi/113218560)` of `a₂₄` in `f₂₄` is a real multiple of `i`. -/
private lemma coeff_a₂₄_eq : -((π : ℂ) * I) / 113218560 = ((-π / 113218560 : ℝ) : ℂ) * I := by
  push_cast; ring

/-- The coefficient `-i/(262080π)` of `b₂₄` in `f₂₄` is a real multiple of `i`. -/
private lemma coeff_b₂₄_eq : -I / (262080 * (π : ℂ)) = ((-1 / (262080 * π) : ℝ) : ℂ) * I := by
  push_cast; ring

/-- A real multiple of `i` times a purely imaginary number is real. -/
private lemma im_ofReal_mul_I_mul {r : ℝ} {w : ℂ} (hw : w.re = 0) : ((r : ℂ) * I * w).im = 0 := by
  simp [Complex.mul_im, hw]

/-- A complex number with zero imaginary part is the coercion of its real part. -/
private lemma ofReal_re_eq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [hz])

/-- [CKMRV, §4] The magic function $f_{24}$ (`f₂₄`) is real-valued: for every
$x \in \mathbb{R}^{24}$, $f_{24}(x) = \operatorname{Re} f_{24}(x)$. -/
public theorem f₂₄_real (x : ℝ²⁴) : ((f₂₄ x).re : ℂ) = f₂₄ x := by
  by_cases hx : x = 0
  · subst hx
    rw [f₂₄_zero]
    simp
  have hu : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  refine ofReal_re_eq_of_im_eq_zero ?_
  simp only [f₂₄, add_apply, smul_apply, smul_eq_mul, a₂₄_apply, b₂₄_apply]
  rw [coeff_a₂₄_eq, coeff_b₂₄_eq, Complex.add_im, im_ofReal_mul_I_mul (a₂₄'_re_eq_zero hu),
    im_ofReal_mul_I_mul (b₂₄'_re_eq_zero hu), add_zero]

/-- [CKMRV, §4] The Fourier transform $\mathcal{F} f_{24}$ of the magic function is real-valued:
for every $x \in \mathbb{R}^{24}$,
$(\mathcal{F} f_{24})(x) = \operatorname{Re} (\mathcal{F} f_{24})(x)$. -/
public theorem fourier_f₂₄_real (x : ℝ²⁴) : ((𝓕 f₂₄ x).re : ℂ) = 𝓕 f₂₄ x := by
  by_cases hx : x = 0
  · subst hx
    rw [fourier_f₂₄_zero]
    simp
  have hu : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  refine ofReal_re_eq_of_im_eq_zero ?_
  rw [fourier_f₂₄]
  simp only [sub_apply, smul_apply, smul_eq_mul, a₂₄_apply, b₂₄_apply]
  rw [coeff_a₂₄_eq, coeff_b₂₄_eq, Complex.sub_im, im_ofReal_mul_I_mul (a₂₄'_re_eq_zero hu),
    im_ofReal_mul_I_mul (b₂₄'_re_eq_zero hu), sub_zero]

end

end MathlibExt.Geometry.SpherePacking.Dim24
