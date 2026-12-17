/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import Mathlib.Algebra.Module.ZLattice.Covolume
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import MathlibExt.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian smoothing above the smoothing parameter

Let `L` be a full-rank lattice spanned by a basis `b`, let `ε > 0`, and let `s > 0` be at least
the smoothing parameter `η_ε(L)`. The continuous Gaussian of width `s` centred at zero, reduced
modulo `L`, is within statistical distance `ε / 2` of the uniform distribution on the fundamental
domain of `b`.

## Main definitions

* `Cslib.Crypto.SmoothingParameter.foldedDensity`: the density of the Gaussian of width `s`,
  periodised over `L`.
* `Cslib.Crypto.SmoothingParameter.uniformDensity`: the constant `1 / covolume L`.
* `Cslib.Crypto.SmoothingParameter.statisticalDistance`: half the `L¹` distance between the two
  densities over `ZSpan.fundamentalDomain b`.

## Main results

* `Cslib.Crypto.SmoothingParameter.smoothingParameter_uniformity`: the statistical distance is at
  most `ε / 2`.

## Implementation notes

The proof follows Micciancio and Regev. Write `ρ_{1/s}(w) = exp (-π s² ‖w‖²)`,
`e(t) = exp (2π i t)` and `L^*` for the dual lattice. Poisson summation over `ℤ^ι`
(`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`) is carried to `L` along the coordinate map
`t ↦ ∑ i, t i • b i`, which maps `ℤ^ι` onto `L` and sends volume to `(covolume L)⁻¹ • volume`.
The Fourier transform of the Gaussian comes from `fourier_gaussian_innerProductSpace`, and `L^*`
is the integer span of the dual basis of `b` (`LinearMap.BilinForm.dualSubmodule_span_of_basis`).
So the folded density at `y` is `(covolume L)⁻¹` times the sum of `ρ_{1/s}(w) e(⟪y, w⟫)` over
`w ∈ L^*`, and it differs from the uniform density by at most `ρ_{1/s}(L^* ∖ {0}) / covolume L` at
every point. Since `smoothingParameter` is an infimum, the proof shows that its admissible widths
are nonempty and closed upwards, and that `s` itself is admissible, so this mass is at most `ε`.

## References

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures* (Lemma 4.1)][micciancio2007gaussian]
-/

@[expose] public section

namespace Cslib.Crypto.SmoothingParameter

set_option autoImplicit false

open InnerProductSpace MeasureTheory Module
open scoped ENNReal

/-- **Folded Gaussian density.** For a lattice `L` and width `s`, the periodised sum at `y`:
`∑_{v ∈ L} (s ^ finrank ℝ E)⁻¹ * gaussianFunction s 0 (y + v)`, where the Gaussian is the
repo's `gaussianFunction`. -/
noncomputable def foldedDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (y : E) : ℝ :=
  ∑' v : L, ((s ^ (Module.finrank ℝ E))⁻¹ *
    Cslib.Crypto.DiscreteGaussian.gaussianFunction (E := E) s 0 (y + (v : E)))

/-- **Uniform density.** For an integer submodule `L`, the reciprocal `1 / covolume(L)`,
where `covolume` is Mathlib's `ZLattice.covolume` with respect to Lebesgue measure
`volume`. For a full-rank lattice this is the constant density of the uniform distribution
on a fundamental domain of `L`. -/
noncomputable def uniformDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) : ℝ :=
  (ZLattice.covolume L MeasureTheory.volume)⁻¹

/-- **Statistical distance from uniform.** Half the `L¹` distance over the cell
`ZSpan.fundamentalDomain b` between `foldedDensity L s` and `uniformDensity L`:
`(1/2) ∫_{y ∈ F} |foldedDensity L s y - uniformDensity L|`. -/
noncomputable def statisticalDistance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in ZSpan.fundamentalDomain b,
    |foldedDensity L s y - uniformDensity L| ∂MeasureTheory.volume

section

open Cslib.Crypto.DiscreteGaussian
open scoped FourierTransform SchwartzMap

/-- The real inner product is a nondegenerate bilinear form. -/
private lemma innerₗ_nondegenerate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).Nondegenerate :=
  ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun y hy ↦ inner_self_eq_zero.mp (hy y)⟩

/-- Pairing coefficients against `b` with coefficients against the dual basis of `b`. -/
private lemma inner_sum_smul_dualBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hB : (innerₗ E).Nondegenerate) (t n : ι → ℝ) :
    ⟪∑ i, t i • b i, ∑ i, n i • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ =
      ∑ i, t i * n i := by
  have h (i j : ι) :
      ⟪b j, LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ = if j = i then 1 else 0 := by
    rw [real_inner_comm]
    exact LinearMap.BilinForm.apply_dualBasis_left hB b i j
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  simp [mul_comm]

/-- The coordinate map `t ↦ ∑ i, t i • b i` of a basis `b`, from Euclidean space. -/
private noncomputable def euclideanEquivOfBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    EuclideanSpace ℝ ι ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).trans b.equivFunL.symm

private lemma euclideanEquivOfBasis_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (t : EuclideanSpace ℝ ι) :
    euclideanEquivOfBasis b t = ∑ i, t i • b i := by
  change b.equivFun.symm (WithLp.ofLp t) = _
  rw [Basis.equivFun_symm_apply]

private lemma inner_euclideanEquivOfBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hB : (innerₗ E).Nondegenerate) (t : EuclideanSpace ℝ ι) (n : ι → ℝ) :
    ⟪euclideanEquivOfBasis b t, ∑ i, n i • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ =
      ⟪t, WithLp.toLp 2 n⟫_ℝ := by
  rw [euclideanEquivOfBasis_apply, inner_sum_smul_dualBasis, PiLp.inner_apply]
  simp [mul_comm]

private lemma gaussianFunction_pos {E : Type*} [NormedAddCommGroup E] (s : ℝ) (c x : E) :
    0 < gaussianFunction s c x :=
  Real.exp_pos _

private lemma gaussianFunction_one_div {E : Type*} [NormedAddCommGroup E] (s : ℝ) (w : E) :
    gaussianFunction (1 / s) 0 w = Real.exp (-Real.pi * ‖w‖ ^ 2 * s ^ 2) := by
  simp only [gaussianFunction, sub_zero, one_div, inv_pow, div_inv_eq_mul]

/-- The Fourier transform of the Gaussian of width `s` is `s ^ n` times the Gaussian of
width `1 / s`. -/
private lemma fourier_gaussianFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (hs : 0 < s) (w : E) :
    𝓕 (fun x : E ↦ (gaussianFunction s 0 x : ℂ)) w =
      ((s ^ finrank ℝ E * gaussianFunction (1 / s) 0 w : ℝ) : ℂ) := by
  have hb : 0 < ((Real.pi / s ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have hfun : (fun x : E ↦ (gaussianFunction s 0 x : ℂ)) =
      fun x ↦ Complex.exp (-((Real.pi / s ^ 2 : ℝ) : ℂ) * ‖x‖ ^ 2) := by
    ext x
    simp only [gaussianFunction, sub_zero, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hfun, fourier_gaussian_innerProductSpace hb]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 : (Real.pi : ℂ) / ((Real.pi / s ^ 2 : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : ((s ^ 2 : ℝ) : ℂ) ^ ((finrank ℝ E : ℂ) / 2) = ((s ^ finrank ℝ E : ℝ) : ℂ) := by
    rw [show ((finrank ℝ E : ℂ) / 2) = (((finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
      Real.sqrt_sq hs.le, Real.rpow_natCast]
  have h3 : -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / ((Real.pi / s ^ 2 : ℝ) : ℂ) =
      ((-Real.pi * ‖w‖ ^ 2 * s ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [h1, h2, h3, gaussianFunction_one_div, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- The Gaussian of width `s > 0` composed with a continuous linear equivalence is a Schwartz
map. -/
private lemma exists_schwartz_gaussian_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Φ : V ≃L[ℝ] E) (s : ℝ) (hs : 0 < s) :
    ∃ G : 𝓢(V, ℂ), ∀ t, G t = (gaussianFunction s 0 (Φ t) : ℂ) := by
  obtain ⟨g, hg⟩ :=
    MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz (E := E)
  have hc : Real.sqrt Real.pi / s ≠ 0 := by positivity
  let S : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E _ hc).toContinuousLinearEquiv
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Φ.trans S) g), fun t ↦ ?_⟩
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, hg]
  have hS : (Φ.trans S) t = (Real.sqrt Real.pi / s) • Φ t := rfl
  rw [hS, norm_smul, gaussianFunction, sub_zero, Real.norm_of_nonneg (by positivity), mul_pow,
    div_pow, Real.sq_sqrt Real.pi_pos.le]
  congr 2
  ring

/-- The coordinate map of `b` multiplies volume by the covolume of the lattice spanned by `b`. -/
private lemma integral_comp_euclideanEquivOfBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (H : E → ℂ) :
    ∫ t, H (euclideanEquivOfBasis b t) =
      (ZLattice.covolume (Submodule.span ℤ (Set.range b)))⁻¹ • ∫ x, H x := by
  set c := ZLattice.covolume (Submodule.span ℤ (Set.range b)) with hc_def
  have hc : 0 < c := ZLattice.covolume_pos _ _
  have hbasis :
      (EuclideanSpace.basisFun ι ℝ).toBasis.map (euclideanEquivOfBasis b).toLinearEquiv = b := by
    classical
    refine Basis.eq_of_apply_eq fun i ↦ ?_
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change euclideanEquivOfBasis b (EuclideanSpace.single i 1) = b i
    rw [euclideanEquivOfBasis_apply]
    simp [PiLp.single_apply]
  have hmap : Measure.map (euclideanEquivOfBasis b) volume = b.addHaar := by
    rw [← (EuclideanSpace.basisFun ι ℝ).addHaar_eq_volume, Basis.map_addHaar, hbasis]
  have hvol : (volume : Measure E) = ENNReal.ofReal c • b.addHaar := by
    rw [Basis.addHaar_def]
    conv_lhs => rw [Measure.addHaarMeasure_unique volume b.parallelepiped]
    congr 1
    rw [Basis.coe_parallelepiped,
      ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume), hc_def,
      ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b volume),
      ofReal_measureReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]
  have hint : ∫ x, H x = c • ∫ x, H x ∂b.addHaar := by
    conv_lhs => rw [hvol]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le]
  rw [hint, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← hmap]
  exact ((euclideanEquivOfBasis b).toHomeomorph.measurableEmbedding.integral_map H).symm

/-- The Fourier coefficients of the Gaussian pulled back along the coordinate map of `b`,
in terms of the dual basis of `b`. -/
private lemma fourier_gaussian_comp_euclideanEquivOfBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hB : (innerₗ E).Nondegenerate) (s : ℝ) (hs : 0 < s) (G : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hG : ∀ t, G t = (gaussianFunction s 0 (euclideanEquivOfBasis b t) : ℂ)) (n : ι → ℝ) :
    𝓕 G (WithLp.toLp 2 n) =
      (((ZLattice.covolume (Submodule.span ℤ (Set.range b)))⁻¹ * (s ^ finrank ℝ E *
        gaussianFunction (1 / s) 0
          (∑ i, n i • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i)) : ℝ) : ℂ) := by
  have h := integral_comp_euclideanEquivOfBasis b (fun x : E ↦
    𝐞 (-⟪x, ∑ i, n i • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ) •
      (gaussianFunction s 0 x : ℂ))
  simp only [inner_euclideanEquivOfBasis, ← hG] at h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, h, ← Real.fourier_eq,
    fourier_gaussianFunction s hs, Complex.real_smul]
  push_cast
  ring

/-- Poisson summation for the Gaussian over the lattice spanned by `b`, indexed by integer
coefficient vectors. -/
private lemma poisson_gaussianFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hB : (innerₗ E).Nondegenerate) (s : ℝ) (hs : 0 < s) (y : E) :
    ∑' n : ι → ℤ, (gaussianFunction s 0 (y + ∑ i, (n i : ℝ) • b i) : ℂ) =
      ∑' n : ι → ℤ, (((ZLattice.covolume (Submodule.span ℤ (Set.range b)))⁻¹ *
        (s ^ finrank ℝ E * gaussianFunction (1 / s) 0
          (∑ i, (n i : ℝ) • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i)) : ℝ) : ℂ) *
        (𝐞 ⟪y, ∑ i, (n i : ℝ) • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ : ℂ) := by
  obtain ⟨G, hG⟩ := exists_schwartz_gaussian_comp (euclideanEquivOfBasis b) s hs
  have h := SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace G ((euclideanEquivOfBasis b).symm y)
  have hl (n : ι → ℤ) : G ((euclideanEquivOfBasis b).symm y + WithLp.toLp 2 (fun i ↦ (n i : ℝ))) =
      (gaussianFunction s 0 (y + ∑ i, (n i : ℝ) • b i) : ℂ) := by
    rw [hG, map_add, ContinuousLinearEquiv.apply_symm_apply, euclideanEquivOfBasis_apply]
  have hr (n : ι → ℤ) : ⟪(WithLp.toLp 2 (fun i ↦ (n i : ℝ)) : EuclideanSpace ℝ ι),
      (euclideanEquivOfBasis b).symm y⟫_ℝ =
      ⟪y, ∑ i, (n i : ℝ) • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i⟫_ℝ := by
    rw [real_inner_comm, ← inner_euclideanEquivOfBasis b hB, ContinuousLinearEquiv.apply_symm_apply]
  simp only [hl, hr, fourier_gaussian_comp_euclideanEquivOfBasis b hB s hs G hG] at h
  exact h

private lemma coe_restrictScalars_equivFun_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (n : ι → ℤ) :
    (((b.restrictScalars ℤ).equivFun.symm n : Submodule.span ℤ (Set.range b)) : E) =
      ∑ i, (n i : ℝ) • b i := by
  simp [Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

/-- The folded density as a sum over integer coefficient vectors. -/
private lemma foldedDensity_span_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (s : ℝ) (y : E) :
    foldedDensity (Submodule.span ℤ (Set.range b)) s y =
      (s ^ finrank ℝ E)⁻¹ * ∑' n : ι → ℤ, gaussianFunction s 0 (y + ∑ i, (n i : ℝ) • b i) := by
  rw [foldedDensity, tsum_mul_left, ← (b.restrictScalars ℤ).equivFun.symm.toEquiv.tsum_eq]
  simp only [LinearEquiv.coe_toEquiv, coe_restrictScalars_equivFun_symm]

private lemma summable_gaussianFunction_sum_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (s : ℝ) (hs : 0 < s) :
    Summable fun n : ι → ℤ ↦ gaussianFunction s 0 (∑ i, (n i : ℝ) • b i) := by
  obtain ⟨-, htop, -⟩ := discreteGaussian_exists (Submodule.span ℤ (Set.range b)) s hs 0
  have h := ENNReal.summable_toReal htop
  simp only [ENNReal.toReal_ofReal (gaussianFunction_pos _ _ _).le] at h
  let e : (ι → ℤ) ≃ ((Submodule.span ℤ (Set.range b) : Submodule ℤ E) : Set E) :=
    (b.restrictScalars ℤ).equivFun.symm.toEquiv
  refine (e.summable_iff.mpr h).congr fun n ↦ ?_
  simp only [Function.comp_apply, e, LinearEquiv.coe_toEquiv]
  rw [coe_restrictScalars_equivFun_symm]

/-- The folded density differs from the uniform density by at most `1 / covolume` times the
Gaussian mass of the nonzero points of the span of the dual basis. -/
private lemma abs_foldedDensity_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hB : (innerₗ E).Nondegenerate) (s : ℝ) (hs : 0 < s) (y : E) :
    |foldedDensity (Submodule.span ℤ (Set.range b)) s y -
        uniformDensity (Submodule.span ℤ (Set.range b))| ≤
      (ZLattice.covolume (Submodule.span ℤ (Set.range b)))⁻¹ *
        ∑' n : ι → ℤ, if n = 0 then 0 else gaussianFunction (1 / s) 0
          (∑ i, (n i : ℝ) • LinearMap.BilinForm.dualBasis (innerₗ E) hB b i) := by
  set c := ZLattice.covolume (Submodule.span ℤ (Set.range b)) with hc_def
  have hc : 0 < c := ZLattice.covolume_pos _ _
  set bd := LinearMap.BilinForm.dualBasis (innerₗ E) hB b
  have hρsum := summable_gaussianFunction_sum_smul bd (1 / s) (by positivity)
  set ρ : (ι → ℤ) → ℝ := fun n ↦ gaussianFunction (1 / s) 0 (∑ i, (n i : ℝ) • bd i) with hρ
  set a : (ι → ℤ) → ℂ := fun n ↦ ((c⁻¹ * ρ n : ℝ) : ℂ) * (𝐞 ⟪y, ∑ i, (n i : ℝ) • bd i⟫_ℝ : ℂ)
    with ha
  have ha_norm (n : ι → ℤ) : ‖a n‖ = c⁻¹ * ρ n := by
    rw [ha, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (gaussianFunction_pos _ _ _).le)]
  have hasum : Summable a :=
    Summable.of_norm (by simpa only [ha_norm] using hρsum.mul_left c⁻¹)
  have hfold : (foldedDensity (Submodule.span ℤ (Set.range b)) s y : ℂ) = ∑' n, a n := by
    rw [foldedDensity_span_eq, Complex.ofReal_mul, Complex.ofReal_tsum,
      poisson_gaussianFunction b hB s hs y, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    simp only [ha, hρ]
    push_cast
    field_simp
    rfl
  have ha0 : a 0 = ((c⁻¹ : ℝ) : ℂ) := by
    simp [ha, hρ, gaussianFunction]
  have hdiff : ((foldedDensity (Submodule.span ℤ (Set.range b)) s y -
      uniformDensity (Submodule.span ℤ (Set.range b)) : ℝ) : ℂ) =
      ∑' n, if n = 0 then 0 else a n := by
    rw [Complex.ofReal_sub, hfold, hasum.tsum_eq_add_tsum_ite 0, ha0, uniformDensity, ← hc_def]
    ring
  have hsum' : Summable fun n : ι → ℤ ↦ if n = 0 then 0 else ρ n :=
    hρsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp [(gaussianFunction_pos _ _ _).le, ρ])
      (fun n ↦ by split_ifs <;> simp [(gaussianFunction_pos _ _ _).le, ρ])
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
  refine tsum_of_norm_bounded (hsum'.hasSum.mul_left c⁻¹) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, ha_norm, le_refl]

/-- The sum over nonzero integer coefficient vectors is at most the Gaussian mass of the
nonzero points of the lattice spanned by `b`. -/
private lemma ofReal_tsum_ite_le_gaussianMass {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) (s : ℝ) (hs : 0 < s) :
    ENNReal.ofReal (∑' n : ι → ℤ,
        if n = 0 then 0 else gaussianFunction s 0 (∑ i, (n i : ℝ) • b i)) ≤
      gaussianMass (E := E) s 0 (↑(Submodule.span ℤ (Set.range b)) \ {0}) := by
  set A : Set E := ↑(Submodule.span ℤ (Set.range b)) \ {0} with hA
  set w : (ι → ℤ) → E := fun n ↦ ∑ i, (n i : ℝ) • b i with hw
  have hw_inj : Function.Injective w := by
    intro n m h
    have h' : (fun i ↦ (n i : ℝ)) = fun i ↦ (m i : ℝ) := by
      apply b.equivFun.symm.injective
      simpa [hw, Basis.equivFun_symm_apply] using h
    funext i
    exact_mod_cast congrFun h' i
  have hw0 : w 0 = 0 := by simp [hw]
  have hw_mem (n : ι → ℤ) : w n ∈ (Submodule.span ℤ (Set.range b) : Set E) := by
    change (∑ i, (n i : ℝ) • b i) ∈ (Submodule.span ℤ (Set.range b) : Set E)
    rw [← coe_restrictScalars_equivFun_symm]
    exact SetLike.coe_mem _
  have hsum' : Summable fun n : ι → ℤ ↦
      if n = 0 then 0 else gaussianFunction s 0 (∑ i, (n i : ℝ) • b i) :=
    (summable_gaussianFunction_sum_smul b s hs).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> simp [(gaussianFunction_pos _ _ _).le])
      (fun n ↦ by split_ifs <;> simp [(gaussianFunction_pos _ _ _).le])
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ by split_ifs <;> simp [(gaussianFunction_pos _ _ _).le]) hsum',
    gaussianMass, tsum_subtype A (fun x ↦ ENNReal.ofReal (gaussianFunction s 0 x))]
  refine le_trans (le_of_eq (tsum_congr fun n ↦ ?_)) (tsum_comp_le_tsum_of_injective hw_inj _)
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, ENNReal.ofReal_zero]
    rw [hw0, Set.indicator_of_notMem (by simp [hA])]
  · have hne : w n ≠ 0 := fun h ↦ hn (hw_inj (h.trans hw0.symm))
    simp only [hn, ↓reduceIte]
    rw [Set.indicator_of_mem (show w n ∈ A from ⟨hw_mem n, hne⟩)]

/-- Above the infimum of the admissible widths, the Gaussian mass of the nonzero lattice points
is at most `ε`. The admissible widths form a nonempty set, since the mass tends to `0`; it is
closed upwards, since the mass is antitone in the width; and the finite partial sums of the
mass are continuous in the width. -/
private lemma gaussianMass_le_of_sInf_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] (ε : ℝ) (hε : 0 < ε) (s : ℝ)
    (hle : sInf {t : ℝ | 0 < t ∧
      gaussianMass (E := E) (1 / t) 0 (↑M \ {0}) ≤ ENNReal.ofReal ε} ≤ s) :
    gaussianMass (E := E) (1 / s) 0 (↑M \ {0}) ≤ ENNReal.ofReal ε := by
  set A : Set E := ↑M \ {0}
  set S := {t : ℝ | 0 < t ∧ gaussianMass (E := E) (1 / t) 0 A ≤ ENNReal.ofReal ε}
  have hanti (t t' : ℝ) (ht : 0 < t) (htt' : t ≤ t') :
      gaussianMass (E := E) (1 / t') 0 A ≤ gaussianMass (E := E) (1 / t) 0 A := by
    refine tsum_le_tsum fun w ↦ ENNReal.ofReal_le_ofReal ?_
    rw [gaussianFunction_one_div, gaussianFunction_one_div]
    refine Real.exp_le_exp.mpr ?_
    have h1 : t ^ 2 ≤ t' ^ 2 := by gcongr
    have h2 : 0 ≤ Real.pi * ‖(w : E)‖ ^ 2 := by positivity
    nlinarith
  have hsum1 : Summable fun w : A ↦ Real.exp (-Real.pi * ‖(w : E)‖ ^ 2) := by
    obtain ⟨-, htop, -⟩ := discreteGaussian_exists M 1 one_pos 0
    have h := ENNReal.summable_toReal htop
    simp only [ENNReal.toReal_ofReal (gaussianFunction_pos _ _ _).le] at h
    have hinj : Function.Injective (fun w : A ↦ (⟨w.1, w.2.1⟩ : (M : Set E))) :=
      fun x y hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)
    refine (h.comp_injective hinj).congr fun w ↦ ?_
    simp [gaussianFunction]
  have hbound (t : ℝ) (ht : 1 ≤ t) (w : A) :
      Real.exp (-Real.pi * ‖(w : E)‖ ^ 2 * t ^ 2) ≤ Real.exp (-Real.pi * ‖(w : E)‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 ≤ t ^ 2 := one_le_pow₀ ht
    have h2 : 0 ≤ Real.pi * ‖(w : E)‖ ^ 2 := by positivity
    nlinarith
  have hne : S.Nonempty := by
    have hT : Filter.Tendsto
        (fun t : ℝ ↦ ∑' w : A, Real.exp (-Real.pi * ‖(w : E)‖ ^ 2 * t ^ 2))
        Filter.atTop (nhds (∑' _ : A, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hsum1 (fun w ↦ ?_) ?_
      · have hw : 0 < ‖(w : E)‖ := norm_pos_iff.mpr w.2.2
        have hneg : -Real.pi * ‖(w : E)‖ ^ 2 < 0 := by
          have := Real.pi_pos
          nlinarith [pow_pos hw 2]
        exact Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg hneg)
      · filter_upwards [Filter.eventually_ge_atTop 1] with t ht w
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hbound t ht w
    rw [tsum_zero] at hT
    obtain ⟨t, ht1, htε⟩ :=
      ((Filter.eventually_ge_atTop 1).and (hT.eventually (gt_mem_nhds hε))).exists
    refine ⟨t, by linarith, ?_⟩
    have hsumt : Summable fun w : A ↦ Real.exp (-Real.pi * ‖(w : E)‖ ^ 2 * t ^ 2) :=
      hsum1.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (hbound t ht1)
    have hm : gaussianMass (E := E) (1 / t) 0 A =
        ENNReal.ofReal (∑' w : A, Real.exp (-Real.pi * ‖(w : E)‖ ^ 2 * t ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hsumt]
      exact tsum_congr fun w ↦ by rw [gaussianFunction_one_div]
    rw [hm]
    exact ENNReal.ofReal_le_ofReal htε.le
  have hgt (t : ℝ) (ht : s < t) : gaussianMass (E := E) (1 / t) 0 A ≤ ENNReal.ofReal ε := by
    obtain ⟨a, haS, hat⟩ := exists_lt_of_csInf_lt hne (hle.trans_lt ht)
    exact (hanti a t haS.1 hat.le).trans haS.2
  rw [gaussianMass, tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  have hcont : Continuous fun t : ℝ ↦
      ∑ w ∈ T, ENNReal.ofReal (Real.exp (-Real.pi * ‖(w : E)‖ ^ 2 * t ^ 2)) :=
    continuous_finsetSum _ fun w _ ↦ ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  simp only [gaussianFunction_one_div]
  refine le_of_tendsto ((hcont.tendsto s).mono_left (nhdsWithin_le_nhds (s := Set.Ioi s))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := (sum_le_tsum T).trans (hgt t ht)
  simpa only [gaussianFunction_one_div] using h

end

/-- **Gaussian smoothing above the smoothing parameter.** Let `L` be a full-rank lattice that
is the integer span of the basis `b`, let `ε > 0`, and let `s > 0` with
`s ≥ η_ε(L) = smoothingParameter L ε`. Then the Gaussian of width `s` centred at zero, reduced
modulo `L`, is within statistical distance `ε / 2` of uniform: `statisticalDistance L b s ≤ ε / 2`,
where `statisticalDistance` is `(1/2)∫` over `ZSpan.fundamentalDomain b` of the absolute
difference between `foldedDensity L s` and `uniformDensity L`.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on
Gaussian Measures", SIAM Journal on Computing 37(1), 2007, Lemma 4.1. -/
public theorem smoothingParameter_uniformity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (hs : 0 < s) (hle : smoothingParameter L ε ≤ s) :
    statisticalDistance L b s ≤ ε / 2 := by
  classical
  subst hb
  have hB := innerₗ_nondegenerate E
  set bd := LinearMap.BilinForm.dualBasis (innerₗ E) hB b
  set c := ZLattice.covolume (Submodule.span ℤ (Set.range b))
  have hc : 0 < c := ZLattice.covolume_pos _ _
  have hdual : dualLattice (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range bd) :=
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) hB b
  have hmass := gaussianMass_le_of_sInf_le (Submodule.span ℤ (Set.range bd)) ε hε s
    (by rwa [smoothingParameter, hdual] at hle)
  have hR := (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    ((ofReal_tsum_ite_le_gaussianMass bd (1 / s) (by positivity)).trans hmass)
  have hpt := abs_foldedDensity_sub_le b hB s hs
  have hF : volume.real (ZSpan.fundamentalDomain b) = c :=
    (ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain b volume)).symm
  have hint : ∫ y in ZSpan.fundamentalDomain b,
      |foldedDensity (Submodule.span ℤ (Set.range b)) s y -
        uniformDensity (Submodule.span ℤ (Set.range b))| ≤ ε := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure E))
      (s := ZSpan.fundamentalDomain b) (C := c⁻¹ * ε)
      (f := fun y ↦ |foldedDensity (Submodule.span ℤ (Set.range b)) s y -
        uniformDensity (Submodule.span ℤ (Set.range b))|)
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top (fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (hpt y).trans (mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hc.le)))
    rw [hF, Real.norm_eq_abs] at h
    calc _ ≤ |_| := le_abs_self _
      _ ≤ c⁻¹ * ε * c := h
      _ = ε := by field_simp
  rw [statisticalDistance]
  linarith

end Cslib.Crypto.SmoothingParameter
