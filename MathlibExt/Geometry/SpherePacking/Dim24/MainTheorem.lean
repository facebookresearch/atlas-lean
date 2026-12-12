/-
Copyright (c) 2025 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Gareth Ma
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MainTheorem.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; adapted to dimension 24 (the magic
function of Cohn, Kumar, Miller, Radchenko and Viazovska scaled by `2`, and the Leech lattice
packing); used the packing densities of `MathlibExt.Geometry.Spherical.EuclideanPackingDensity`
and the optimal density `Δ 24`; computed the Fourier transform of the scaled function with
`MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply` and applied the bound through
`MathlibExt.Geometry.PackingBounds.FullAdmissible`.
-/
module

public import MathlibExt.Geometry.SpherePacking.Comparison
public import MathlibExt.Geometry.SpherePacking.Leech.Density
public import MathlibExt.Geometry.SpherePacking.PoissonLattice
public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.FourierSign

/-!
# Optimal sphere packing in dimension 24

We scale the magic function `f₂₄` of [CKMRV, §4] by `2`, transfer to the scaled function
`scaledMagic₂₄` the Cohn–Elkies conditions that [CKMRV] prove for `f₂₄` (`f₂₄_zero`,
`fourier_f₂₄_zero`, `f₂₄_real`, `fourier_f₂₄_real`, `re_f₂₄_nonpos`, `re_fourier_f₂₄_nonneg`), and
combine the Cohn–Elkies linear programming bound with the density `π¹²/12!` of the Leech lattice
packing.

## Main definitions

* `scaledMagic₂₄`: the Schwartz function `x ↦ f₂₄ (2 • x)` on `ℝ²⁴`.

## Main statements

* `fourier_scaledMagic₂₄_apply`: `𝓕 scaledMagic₂₄ x = 2⁻²⁴ • 𝓕 f₂₄ (2⁻¹ • x)`.
* `optimalDensity_twentyFour`: the optimal density `Δ 24` of packings of open unit balls in `ℝ²⁴`
  is `π¹²/12!`.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Theorem 1.1 and §4.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open scoped FourierTransform ENNReal SchwartzMap
open SchwartzMap MeasureTheory Real Metric

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- The scaled magic function $x \mapsto f_{24}(2x)$, a Schwartz function on $\mathbb{R}^{24}$,
where $f_{24}$ is the magic function `f₂₄` of [CKMRV, §4]: the Cohn–Elkies function for
$\mathbb{R}^{24}$ with separation $1$. -/
@[expose] public noncomputable def scaledMagic₂₄ : 𝓢(ℝ²⁴, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero (K := ℝ) (M := ℝ²⁴) 2 two_ne_zero).toContinuousLinearEquiv f₂₄

/-- For $x \in \mathbb{R}^{24}$, `scaledMagic₂₄` takes the value $f_{24}(2x)$ at $x$. -/
public theorem scaledMagic₂₄_apply (x : ℝ²⁴) : scaledMagic₂₄ x = f₂₄ ((2 : ℝ) • x) := by
  simp [scaledMagic₂₄]

/-- The Fourier transform of the scaled magic function: for $x \in \mathbb{R}^{24}$, the Fourier
transform $\mathcal{F}$ (with $\mathcal{F}g(\xi) = \int g(y)\, e^{-2\pi i \langle y, \xi \rangle}\,
dy$) of `scaledMagic₂₄` is $2^{-24}\, \mathcal{F}f_{24}(x/2)$ at $x$. -/
public theorem fourier_scaledMagic₂₄_apply (x : ℝ²⁴) :
    𝓕 scaledMagic₂₄ x = ((2 : ℝ) ^ 24)⁻¹ • 𝓕 f₂₄ ((2⁻¹ : ℝ) • x) := by
  rw [scaledMagic₂₄, MathlibExt.Fourier.fourier_comp_smulOfNeZero_apply,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- `scaledMagic₂₄` as an admissible function of the full Cohn–Elkies linear program in `ℝ²⁴`. -/
private noncomputable def scaledMagic₂₄Admissible : PackingBounds.FullAdmissible 24 where
  function := scaledMagic₂₄
  real x := by
    simpa [scaledMagic₂₄_apply] using (congrArg Complex.im (f₂₄_real ((2 : ℝ) • x))).symm
  fourier_real x := by
    rw [fourier_scaledMagic₂₄_apply, Complex.smul_im]
    simpa using (congrArg Complex.im (fourier_f₂₄_real ((2⁻¹ : ℝ) • x))).symm
  fourier_nonneg x := by
    rw [fourier_scaledMagic₂₄_apply, Complex.smul_re]
    exact smul_nonneg (by positivity) (re_fourier_f₂₄_nonneg _)
  fourier_zero_pos := by
    rw [fourier_scaledMagic₂₄_apply, smul_zero, fourier_f₂₄_zero, Complex.real_smul, mul_one,
      Complex.ofReal_re]
    positivity
  outside_nonpos x hx := by
    rw [scaledMagic₂₄_apply]
    refine re_f₂₄_nonpos ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]
    nlinarith [mul_le_mul hx hx zero_le_one (norm_nonneg x)]

/-- **Optimal sphere packing in dimension 24** [CKMRV, Theorem 1.1]: the optimal density
$\Delta(24)$, the supremum of the densities of all packings of open unit balls in
$\mathbb{R}^{24}$, is $\pi^{12}/12!$. -/
public theorem optimalDensity_twentyFour :
    MathlibExt.Geometry.KeplerPackingComparison.Δ 24 =
      Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  have hvol : volume.real (ball (0 : ℝ²⁴) (1 / 2)) =
      (1 / 2 : ℝ) ^ 24 * (π ^ 12 / (Nat.factorial 12 : ℝ)) := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 12) (by simp),
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  refine optimalDensity_eq_of_linearProgrammingBound (by norm_num) scaledMagic₂₄Admissible
    Leech.leechLatticePacking.toEuclideanPacking ?_ Leech.upperDensity_leechLatticePacking
  rw [PackingBounds.fullQuotient]
  change (scaledMagic₂₄ 0).re / (𝓕 scaledMagic₂₄ 0).re * volume.real (ball (0 : ℝ²⁴) (1 / 2)) = _
  rw [scaledMagic₂₄_apply, smul_zero, f₂₄_zero, fourier_scaledMagic₂₄_apply, smul_zero,
    fourier_f₂₄_zero, Complex.real_smul, mul_one, hvol, Complex.one_re, Complex.ofReal_re]
  ring

end MathlibExt.Geometry.SpherePacking.Dim24
