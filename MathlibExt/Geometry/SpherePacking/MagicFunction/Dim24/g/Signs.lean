/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/UpperBound.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/
module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.Basic
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.LaplaceB

/-!
# The sign condition on the 24-dimensional magic function

For `‖x‖² > 4` we combine the Laplace representations of `a₂₄` and `b₂₄` [CKMRV, (2.7), (3.5)]
into the representation
`f₂₄ x = (π/28304640) sin²(π‖x‖²/2) ∫₀^∞ A₂₄(t) e^{-π‖x‖²t} dt` [CKMRV, §4, p. 11], where
`A₂₄ = t¹⁰ φ(i/t) - (432/π²) ψ_I(it)` is negative [CKMRV, (4.1)]. Hence `f₂₄ x ≤ 0` for
`‖x‖² > 4`, and by continuity for `‖x‖² ≥ 4` [CKMRV, §4].

## Main statements

* `coeff_a₂₄_mul_four_I`, `coeff_b₂₄_mul_neg_four_I`: the coefficients of `f₂₄` times the factors
  of the Laplace representations, `π/28304640` and `-(π/28304640)(432/π²)`.
* `f₂₄_apply_eq_integral_A₂₄`: the Laplace representation of `f₂₄ x` for `‖x‖² > 4`.
* `re_f₂₄_nonpos`: `(f₂₄ x).re ≤ 0` whenever `‖x‖² ≥ 4`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Section 4.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform SchwartzMap Topology
open Complex Real SchwartzMap MeasureTheory Filter Set b.RealIntegrals

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

noncomputable section

/-- For `t > 0`, the kernel `A₂₄ t` as a complex number is `t¹⁰ φ(i/t) - (432/π²) ψ_I(it)`. -/
private lemma ofReal_A₂₄ {t : ℝ} (ht : 0 < t) :
    (A₂₄ t : ℂ) = (t : ℂ) ^ 10 * φ₂₄'' (I / t) - ((432 / π ^ 2 : ℝ) : ℂ) * ψI₂₄' (I * t) := by
  have hφ : φ₂₄'' (I / t) = ((φ₂₄'' (I / t)).re : ℂ) :=
    Complex.ext rfl (by simp [im_φ₂₄''_I_div ht])
  have hψ : ψI₂₄' (I * t) = ((ψI₂₄' (I * t)).re : ℂ) :=
    Complex.ext rfl (by simp [im_ψI₂₄'_I_mul ht])
  rw [hφ, hψ, A₂₄]
  push_cast
  ring

/-- For `u > 4`, the Laplace transform of `A₂₄` splits into the Laplace integrals of
`a₂₄` and `b₂₄` [CKMRV, (2.7), (3.5)]. -/
private lemma ofReal_integral_A₂₄ {u : ℝ} (hu : 4 < u) :
    ((∫ t in Ioi (0 : ℝ), A₂₄ t * Real.exp (-π * u * t) : ℝ) : ℂ) =
      (∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * Real.exp (-π * u * t)) -
        ((432 / π ^ 2 : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), ψI₂₄' (I * t) * Real.exp (-π * u * t) := by
  rw [← integral_complex_ofReal, ← integral_const_mul,
    ← integral_sub (aLaplaceIntegrand₂₄_integrableOn hu)
      (Integrable.const_mul (bLaplaceIntegrand₂₄_integrableOn hu) _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [Complex.ofReal_mul, ofReal_A₂₄ ht]
  ring

/-- The coefficient $-\frac{\pi i}{113218560}$ of $a_{24}$ in $f_{24}$ times the factor $4i$ of
the Laplace representation [CKMRV, (2.7)] is $\frac{\pi}{28304640}$. -/
public lemma coeff_a₂₄_mul_four_I : (-((π : ℂ) * I) / 113218560) * (4 * I) = π / 28304640 := by
  linear_combination (-(π : ℂ) / 28304640) * I_sq

/-- The coefficient $-\frac{i}{262080\,\pi}$ of $b_{24}$ in $f_{24}$ times the factor $-4i$ of
the Laplace representation [CKMRV, (3.5)] is $-\frac{\pi}{28304640} \cdot \frac{432}{\pi^2}$. -/
public lemma coeff_b₂₄_mul_neg_four_I :
    (-I / (262080 * (π : ℂ))) * (-4 * I) = -((π : ℂ) / 28304640 * (432 / (π : ℂ) ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  rw [show (π : ℂ) / 28304640 * (432 / (π : ℂ) ^ 2) = 1 / (65520 * π) by field_simp; ring]
  linear_combination (1 / (65520 * (π : ℂ))) * I_sq

/-- The radial form of `f₂₄_apply_eq_integral_A₂₄`. -/
private lemma f₂₄_radial_eq_integral_A₂₄ {u : ℝ} (hu : 4 < u) :
    (-((π : ℂ) * I) / 113218560) * a₂₄' u + (-I / (262080 * (π : ℂ))) * b₂₄' u =
      ((π / 28304640 * Real.sin (π * u / 2) ^ 2 *
        ∫ t in Ioi (0 : ℝ), A₂₄ t * Real.exp (-π * u * t) : ℝ) : ℂ) := by
  rw [a₂₄Radial_eq_laplace _ hu, b₂₄Radial_eq_laplace _ hu, Complex.ofReal_mul,
    ofReal_integral_A₂₄ hu]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination
    ((Real.sin (π * u / 2) : ℂ) ^ 2 *
        ∫ t in Ioi (0 : ℝ), ((t : ℂ) ^ 10 * φ₂₄'' (I / t)) * Real.exp (-π * u * t)) *
      coeff_a₂₄_mul_four_I +
    ((Real.sin (π * u / 2) : ℂ) ^ 2 *
        ∫ t in Ioi (0 : ℝ), ψI₂₄' (I * t) * Real.exp (-π * u * t)) * coeff_b₂₄_mul_neg_four_I

/-- [CKMRV, §4, p. 11] For $x \in \mathbb{R}^{24}$ with $\lVert x\rVert^2 > 4$,

$$f_{24}(x) = \frac{\pi}{28304640} \sin^2\!\left(\frac{\pi \lVert x\rVert^2}{2}\right)
\int_0^\infty A_{24}(t)\, e^{-\pi \lVert x\rVert^2 t}\, dt,$$

where $A_{24}$ (`A₂₄`) is $28304640/\pi$ times the kernel $A$ of [CKMRV, §4]. -/
public theorem f₂₄_apply_eq_integral_A₂₄ {x : ℝ²⁴} (hx : 4 < ‖x‖ ^ 2) :
    f₂₄ x = ((π / 28304640 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
      ∫ t in Ioi (0 : ℝ), A₂₄ t * Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) := by
  simp only [f₂₄, add_apply, smul_apply, smul_eq_mul, a₂₄_apply, b₂₄_apply]
  exact f₂₄_radial_eq_integral_A₂₄ hx

/-- The sign condition for `‖x‖² > 4`. -/
private lemma re_f₂₄_nonpos_of_lt {x : ℝ²⁴} (hx : 4 < ‖x‖ ^ 2) : (f₂₄ x).re ≤ 0 := by
  rw [f₂₄_apply_eq_integral_A₂₄ hx, Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (setIntegral_nonpos measurableSet_Ioi fun t ht =>
      mul_nonpos_of_nonpos_of_nonneg (A₂₄_neg ht).le (Real.exp_pos _).le)

/-- [CKMRV, §4] The magic function satisfies the first Cohn–Elkies sign condition: for
$x \in \mathbb{R}^{24}$ with $\lVert x\rVert^2 \ge 4$, that is $\lVert x\rVert \ge 2$,
$\operatorname{Re} f_{24}(x) \le 0$. -/
public theorem re_f₂₄_nonpos {x : ℝ²⁴} (hx : 4 ≤ ‖x‖ ^ 2) : (f₂₄ x).re ≤ 0 := by
  have hcont : Continuous fun v : ℝ => (f₂₄ (v • x)).re :=
    Complex.continuous_re.comp ((SchwartzMap.continuous f₂₄).comp
      (continuous_id.smul continuous_const))
  have hlim : Tendsto (fun v : ℝ => (f₂₄ (v • x)).re) (𝓝[>] 1) (𝓝 (f₂₄ x).re) := by
    have h := hcont.tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 1 < v)
  refine re_f₂₄_nonpos_of_lt ?_
  rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
  nlinarith [mul_pos (mul_pos (sub_pos.2 hv) (by linarith : (0 : ℝ) < v + 1))
    (by linarith : (0 : ℝ) < ‖x‖ ^ 2)]

end

end MathlibExt.Geometry.SpherePacking.Dim24
