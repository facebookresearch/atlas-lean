/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Equipartition for a quadratic degree of freedom

In the classical canonical ensemble at temperature `T > 0`, a coordinate entering the energy
only through a term `a * q ^ 2` with `a > 0` carries mean energy `kB * T / 2`, for any
measurable remainder `K` of the other coordinates whose Boltzmann weight `exp (-β * K)` is
integrable with positive integral. More generally, a symmetric positive-definite quadratic
form in `n` variables carries mean energy `n * kB * T / 2`.

The tilt of a product measure by a sum is the product of the tilts, so the canonical measure
splits into its `q` and `z` factors and `q` is independent of `z`. The one-dimensional tilt is
identified with a centered Gaussian by direct comparison of densities, and its second moment
comes from the Gaussian variance. The matrix case is diagonalized by the spectral theorem
through a volume-preserving orthogonal change of variables, reducing both the partition
function and the mean to products of one-dimensional Gaussian integrals.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §§39-4, 40-6 and 41-1,
https://www.feynmanlectures.caltech.edu/I_39.html,
https://www.feynmanlectures.caltech.edu/I_40.html,
https://www.feynmanlectures.caltech.edu/I_41.html;
R. Fitzpatrick, *Thermodynamics and Statistical Mechanics*, Ch. 7, "Equipartition Theorem",
Eqs. (7.124)–(7.135), https://farside.ph.utexas.edu/teaching/sm1/Thermalhtml/node82.html;
California Institute of Technology, *Physics 127a*, Lecture 7, "Canonical Ensemble – Simple
Examples", Eqs. (2)–(7), http://crossgroup.caltech.edu/Ph127/a/Lecture_7.pdf;
R. C. Tolman, *The Principles of Statistical Mechanics* (Oxford University Press, 1938), §35,
"The general principle of equipartition", Eqs. (35.5)–(35.6), pp. 95–97 (the general principle
`⟨q_i ∂ε/∂q_i⟩ = kT`, which covers energies with cross terms).
-/

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace MathlibExt.Physics

open Real

/-- Second moment of a centered real Gaussian: `∫ x² = v`. -/
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

/-- The square is integrable under a centered real Gaussian. -/
private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x => x ^ 2) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

/-- A 1D quadratic tilt of Lebesgue measure is a centered Gaussian. -/
private lemma tilted_quadratic_eq_gaussianReal {c : ℝ} (hc : 0 < c) :
    volume.tilted (fun q : ℝ => -c * q ^ 2)
      = gaussianReal 0 (1 / (2 * c)).toNNReal := by
  have hc' : (0 : ℝ) < 1 / (2 * c) := by positivity
  have hv : (1 / (2 * c)).toNNReal ≠ 0 := by positivity
  have hZ : ∫ x : ℝ, Real.exp (-c * x ^ 2) = √(π / c) := integral_gaussian c
  have hvr : ((1 / (2 * c)).toNNReal : ℝ) = 1 / (2 * c) :=
    Real.coe_toNNReal _ hc'.le
  have hid : ∀ q : ℝ, Real.exp (-c * q ^ 2) / √(π / c)
      = (√(2 * π * (1 / (2 * c))))⁻¹
        * Real.exp (-(q - 0) ^ 2 / (2 * (1 / (2 * c)))) := by
    intro q
    have hcne : c ≠ 0 := hc.ne'
    have e1 : (2 : ℝ) * π * (1 / (2 * c)) = π / c := by field
    have e2 : (-(q - 0) ^ 2 / (2 * (1 / (2 * c)))) = -c * q ^ 2 := by
      field_simp
      ring
    rw [e1, e2]
    ring
  rw [gaussianReal_of_var_ne_zero _ hv]
  simp only [Measure.tilted]
  refine withDensity_congr_ae (ae_of_all _ fun q => ?_)
  simp only [gaussianPDF, gaussianPDFReal]
  rw [hZ, hvr]
  congr 1
  exact hid q

/-- A tilt by a sum on a product space is the product of the tilts. -/
private lemma tilted_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ}
    (hf : Integrable (fun x => Real.exp (f x)) μ)
    (hg : Integrable (fun y => Real.exp (g y)) ν) :
    (μ.prod ν).tilted (fun z => f z.1 + g z.2) = (μ.tilted f).prod (ν.tilted g) := by
  have hfm : AEMeasurable f μ := aemeasurable_of_aemeasurable_exp hf.1.aemeasurable
  have hgm : AEMeasurable g ν := aemeasurable_of_aemeasurable_exp hg.1.aemeasurable
  have hZ : ∫ z, Real.exp (f z.1 + g z.2) ∂(μ.prod ν)
      = (∫ x, Real.exp (f x) ∂μ) * (∫ y, Real.exp (g y) ∂ν) := by
    have h := integral_prod_mul (μ := μ) (ν := ν)
      (fun x => Real.exp (f x)) (fun y => Real.exp (g y))
    simpa [Real.exp_add] using h
  have hdf : AEMeasurable
      (fun x => ENNReal.ofReal (Real.exp (f x) / ∫ x, Real.exp (f x) ∂μ)) μ :=
    ((measurable_exp.comp_aemeasurable hfm).div_const _).ennreal_ofReal
  have hdg : AEMeasurable
      (fun y => ENNReal.ofReal (Real.exp (g y) / ∫ y, Real.exp (g y) ∂ν)) ν :=
    ((measurable_exp.comp_aemeasurable hgm).div_const _).ennreal_ofReal
  simp only [Measure.tilted]
  rw [hZ, prod_withDensity₀ hdf hdg]
  refine withDensity_congr_ae (ae_of_all _ fun z => ?_)
  have hexp : Real.exp (f z.1 + g z.2)
        / ((∫ x, Real.exp (f x) ∂μ) * (∫ y, Real.exp (g y) ∂ν))
      = (Real.exp (f z.1) / (∫ x, Real.exp (f x) ∂μ))
        * (Real.exp (g z.2) / (∫ y, Real.exp (g y) ∂ν)) := by
    rw [Real.exp_add]
    ring
  have hdiv : (0 : ℝ) ≤ Real.exp (f z.1) / (∫ x, Real.exp (f x) ∂μ) :=
    div_nonneg (Real.exp_pos _).le
      (integral_nonneg (fun x => (Real.exp_pos _).le))
  dsimp only
  rw [hexp, ENNReal.ofReal_mul hdiv]

/-- `x² * exp(-c * x²)` is integrable for `c > 0`. -/
private lemma integrable_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => (x ^ 2) * Real.exp (-c * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hc (show (-1 : ℝ) < 2 by norm_num)
  simpa [Real.rpow_two] using h

/-- Unnormalized second moment of a 1D quadratic Boltzmann weight. -/
private lemma moment_two_mul {c : ℝ} (hc : 0 < c) :
    ∫ y : ℝ, (y ^ 2) * Real.exp (-c * y ^ 2)
      = (∫ y : ℝ, Real.exp (-c * y ^ 2)) * (1 / (2 * c)) := by
  have hZne : (∫ y : ℝ, Real.exp (-c * y ^ 2)) ≠ 0 := by
    rw [integral_gaussian c]
    positivity
  have htilt := integral_tilted (μ := volume)
    (fun q : ℝ => -c * q ^ 2) (fun q : ℝ => q ^ 2)
  rw [tilted_quadratic_eq_gaussianReal hc, integral_sq_gaussianReal_zero] at htilt
  simp only [smul_eq_mul] at htilt
  have hrw : (fun q : ℝ => (Real.exp (-c * q ^ 2)
      / ∫ y, Real.exp (-c * y ^ 2)) * q ^ 2)
      = fun q => (∫ y, Real.exp (-c * y ^ 2))⁻¹
        * ((q ^ 2) * Real.exp (-c * q ^ 2)) := by
    ext q
    ring
  rw [hrw, integral_const_mul] at htilt
  have hvr : (((1 / (2 * c)).toNNReal : ℝ≥0) : ℝ) = 1 / (2 * c) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hvr] at htilt
  have hM : (∫ y : ℝ, (y ^ 2) * Real.exp (-c * y ^ 2))
      = (∫ y : ℝ, Real.exp (-c * y ^ 2)) * ((∫ y : ℝ, Real.exp (-c * y ^ 2))⁻¹
        * (∫ y : ℝ, (y ^ 2) * Real.exp (-c * y ^ 2))) := by
    rw [← mul_assoc, mul_inv_cancel₀ hZne, one_mul]
  rw [← htilt] at hM
  exact hM

/-- The eigenvector matrix of a real positive-definite matrix is orthogonal. -/
private lemma spectral_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
      * (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- Quadratic form of an orthogonally diagonalized matrix. -/
private lemma orthogonal_diagonal {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hUW : Uᵀ * U = 1)
    (hspec : A = U * Matrix.diagonal d * Uᵀ) (y : Fin n → ℝ) :
    (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ i, d i * (y i) ^ 2 := by
  have hUy : Uᵀ *ᵥ (U *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, hUW, Matrix.one_mulVec]
  have hAU : A *ᵥ (U *ᵥ y) = U *ᵥ (Matrix.diagonal d *ᵥ y) := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUy]
  have hortho : ∀ w z : Fin n → ℝ, (U *ᵥ w) ⬝ᵥ (U *ᵥ z) = w ⬝ᵥ z := by
    intro w z
    rw [Matrix.dotProduct_mulVec]
    have hvecMul : (U *ᵥ w) ᵥ* U = w := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUW, Matrix.one_mulVec]
    rw [hvecMul]
  rw [hAU, hortho]
  have hsum : ∀ i : Fin n, (∑ x, Matrix.diagonal d i x * y x) = d i * y i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro b _ hbi
      rw [Matrix.diagonal_apply_ne _ hbi.symm, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsum i]
  ring

/-- The quadratic form in eigenvector coordinates is diagonal. -/
private lemma spectral_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (y : Fin n → ℝ) :
    ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) ⬝ᵥ
      (A *ᵥ ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ y))
      = ∑ i, hA.isHermitian.eigenvalues i * (y i) ^ 2 := by
  have hUW0 := spectral_orthogonal hA
  have hspec0 := hA.isHermitian.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hspec0
  generalize (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = U
    at hUW0 hspec0 ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec0
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hspec0
  exact orthogonal_diagonal hUW0 hspec0 y

/-- The eigenvector matrix has determinant `±1`. -/
private lemma spectral_det_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (Matrix.det (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) ^ 2 = 1 := by
  have hUW0 := spectral_orthogonal hA
  have h := congrArg Matrix.det hUW0
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [pow_two]
  exact h

/-- The eigenvector change of variables preserves Lebesgue measure. -/
private lemma spectral_volume_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    Measure.map
        (Matrix.toLin' (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
        volume = (volume : Measure (Fin n → ℝ)) := by
  have hdet : Matrix.det (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h
    have h2 := spectral_det_sq hA
    rw [h] at h2
    simp at h2
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet]
  have habs : |(Matrix.det (hA.isHermitian.eigenvectorUnitary
      : Matrix (Fin n) (Fin n) ℝ))⁻¹| = 1 := by
    have h2 := spectral_det_sq hA
    rcases sq_eq_one_iff.mp h2 with h | h <;> rw [h] <;> simp
  rw [habs, ENNReal.ofReal_one, one_smul]

/-- The quadratic form of a real matrix is continuous. -/
private lemma continuous_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.mul (continuous_apply i) (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_apply j)

/-- Integral change of variables under a volume-preserving linear map. -/
private lemma integral_comp_toLin' {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hmap : Measure.map (Matrix.toLin' U) volume = (volume : Measure (Fin n → ℝ)))
    (F : (Fin n → ℝ) → ℝ) (hF : AEStronglyMeasurable F volume) :
    ∫ q, F q = ∫ y, F (U *ᵥ y) := by
  have hU : AEMeasurable (Matrix.toLin' U) (volume : Measure (Fin n → ℝ)) :=
    (Matrix.toLin' U).continuous_of_finiteDimensional.measurable.aemeasurable
  have h1 : ∫ q, F q ∂(Measure.map (Matrix.toLin' U) volume)
      = ∫ y, F (Matrix.toLin' U y) ∂volume :=
    integral_map hU (by rwa [hmap])
  rw [hmap] at h1
  simpa only [Matrix.toLin'_apply] using h1

/-- Integrability change of variables under a volume-preserving linear map. -/
private lemma integrable_comp_toLin' {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hmap : Measure.map (Matrix.toLin' U) volume = (volume : Measure (Fin n → ℝ)))
    (F : (Fin n → ℝ) → ℝ) (hF : AEStronglyMeasurable F volume) :
    Integrable F volume ↔ Integrable (fun y => F (U *ᵥ y)) volume := by
  have hU : AEMeasurable (Matrix.toLin' U) (volume : Measure (Fin n → ℝ)) :=
    (Matrix.toLin' U).continuous_of_finiteDimensional.measurable.aemeasurable
  have h1 := integrable_map_measure (μ := volume) (f := ⇑(Matrix.toLin' U)) (g := F)
    (by rwa [hmap]) hU
  rw [hmap] at h1
  simpa only [Matrix.toLin'_apply, Function.comp_def] using h1

/-- Partition function of a diagonal quadratic Boltzmann weight. -/
private lemma diagonal_partition {n : ℕ} {β : ℝ} {ev : Fin n → ℝ} :
    (∫ y : Fin n → ℝ, Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
      = ∏ i, √(π / (β * ev i)) := by
  have hexp : (fun y : Fin n → ℝ => Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
      = (fun y => ∏ i, Real.exp (-(β * ev i) * (y i) ^ 2)) := by
    ext y
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  rw [hexp]
  have hF : (∫ y : Fin n → ℝ, ∏ i, Real.exp (-(β * ev i) * (y i) ^ 2))
      = ∏ i, ∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2) :=
    integral_fintype_prod_volume_eq_prod
      (fun i (t : ℝ) => Real.exp (-(β * ev i) * t ^ 2))
  rw [hF]
  apply Finset.prod_congr rfl
  intro i _
  exact integral_gaussian _

/-- Integrability of a diagonal quadratic Boltzmann weight. -/
private lemma diagonal_integrable {n : ℕ} {β : ℝ} (hβ : 0 < β) {ev : Fin n → ℝ}
    (hev : ∀ i, 0 < ev i) :
    Integrable (fun y : Fin n → ℝ => Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) volume := by
  have hexp : (fun y : Fin n → ℝ => Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
      = (fun y => ∏ i, Real.exp (-(β * ev i) * (y i) ^ 2)) := by
    ext y
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  rw [hexp, volume_pi]
  exact Integrable.fintype_prod (fun i => integrable_exp_neg_mul_sq (mul_pos hβ (hev i)))

/-- Integrability of one summand of a diagonal quadratic Boltzmann mean. -/
private lemma diagonal_term_integrable {n : ℕ} {β : ℝ} (hβ : 0 < β) {ev : Fin n → ℝ}
    (hev : ∀ i, 0 < ev i) (i : Fin n) :
    Integrable (fun y : Fin n → ℝ => (ev i * (y i) ^ 2)
      * Real.exp (-β * ∑ j, ev j * (y j) ^ 2)) volume := by
  have hee : ∀ y : Fin n → ℝ, Real.exp (-β * ∑ j, ev j * (y j) ^ 2)
      = ∏ j, Real.exp (-(β * ev j) * (y j) ^ 2) := by
    intro y
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring
  have hgi : (fun y : Fin n → ℝ => (ev i * (y i) ^ 2)
      * Real.exp (-β * ∑ j, ev j * (y j) ^ 2))
      = (fun y => ∏ j, ((if j = i then ev j * (y j) ^ 2 else 1)
        * Real.exp (-(β * ev j) * (y j) ^ 2))) := by
    ext y
    rw [hee y, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp [Finset.mem_univ]
  rw [hgi, volume_pi]
  refine Integrable.fintype_prod (f := fun j (t : ℝ) =>
    ((if j = i then ev j * t ^ 2 else 1) * Real.exp (-(β * ev j) * t ^ 2))) ?_
  intro j
  change Integrable (fun t : ℝ => ((if j = i then ev j * t ^ 2 else 1))
    * Real.exp (-(β * ev j) * t ^ 2)) volume
  by_cases hji : j = i
  · rw [hji]
    have heq : (fun t : ℝ => ((if i = i then ev i * t ^ 2 else 1))
        * Real.exp (-(β * ev i) * t ^ 2))
        = (fun t => ev i * ((t ^ 2) * Real.exp (-(β * ev i) * t ^ 2))) := by
      ext t
      simp only [ite_true]
      ring
    rw [heq]
    exact (integrable_sq_mul_exp_neg_mul_sq (mul_pos hβ (hev i))).const_mul (ev i)
  · have heq : (fun t : ℝ => ((if j = i then ev j * t ^ 2 else 1))
        * Real.exp (-(β * ev j) * t ^ 2))
        = (fun t => Real.exp (-(β * ev j) * t ^ 2)) := by
      ext t
      simp only [hji, ite_false, one_mul]
    rw [heq]
    exact integrable_exp_neg_mul_sq (mul_pos hβ (hev j))

/-- Unnormalized mean of a diagonal quadratic Boltzmann weight. -/
private lemma diagonal_moment {n : ℕ} {β : ℝ} (hβ : 0 < β) {ev : Fin n → ℝ}
    (hev : ∀ i, 0 < ev i) :
    (∫ y : Fin n → ℝ, (∑ i, ev i * (y i) ^ 2)
        * Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
      = ∑ i, (ev i * (∫ t : ℝ, (t ^ 2) * Real.exp (-(β * ev i) * t ^ 2)))
        * ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)) := by
  have hee : ∀ y : Fin n → ℝ, Real.exp (-β * ∑ j, ev j * (y j) ^ 2)
      = ∏ j, Real.exp (-(β * ev j) * (y j) ^ 2) := by
    intro y
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring
  have hgi : ∀ i : Fin n, (fun y : Fin n → ℝ => (ev i * (y i) ^ 2)
        * Real.exp (-β * ∑ j, ev j * (y j) ^ 2))
      = (fun y => ∏ j, ((if j = i then ev j * (y j) ^ 2 else 1)
        * Real.exp (-(β * ev j) * (y j) ^ 2))) := by
    intro i
    ext y
    rw [hee y, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq']
    simp [Finset.mem_univ]
  have hinti : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ => (ev i * (y i) ^ 2)
      * Real.exp (-β * ∑ j, ev j * (y j) ^ 2)) volume :=
    fun i => diagonal_term_integrable hβ hev i
  have hsum : (fun y : Fin n → ℝ => (∑ i, ev i * (y i) ^ 2)
      * Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
      = (fun y => ∑ i, (ev i * (y i) ^ 2) * Real.exp (-β * ∑ j, ev j * (y j) ^ 2)) := by
    ext y
    rw [Finset.sum_mul]
  rw [hsum, integral_finsetSum _ (fun i _ => hinti i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hgi i]
  have hF : (∫ y : Fin n → ℝ, ∏ j, ((if j = i then ev j * (y j) ^ 2 else 1)
      * Real.exp (-(β * ev j) * (y j) ^ 2)))
      = ∏ j, ∫ t : ℝ, ((if j = i then ev j * t ^ 2 else 1)
        * Real.exp (-(β * ev j) * t ^ 2)) :=
    integral_fintype_prod_volume_eq_prod (fun j (t : ℝ) =>
      ((if j = i then ev j * t ^ 2 else 1) * Real.exp (-(β * ev j) * t ^ 2)))
  rw [hF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have h1 : (∫ t : ℝ, ((if i = i then ev i * t ^ 2 else 1))
        * Real.exp (-(β * ev i) * t ^ 2))
        = ev i * (∫ t : ℝ, (t ^ 2) * Real.exp (-(β * ev i) * t ^ 2)) := by
      have heq : (fun t : ℝ => ((if i = i then ev i * t ^ 2 else 1))
          * Real.exp (-(β * ev i) * t ^ 2))
          = (fun t => ev i * ((t ^ 2) * Real.exp (-(β * ev i) * t ^ 2))) := by
        ext t
        simp only [ite_true]
        ring
      rw [heq, integral_const_mul]
    exact h1
  · apply Finset.prod_congr rfl
    intro j hj
    have heq : (fun t : ℝ => ((if j = i then ev j * t ^ 2 else 1))
        * Real.exp (-(β * ev j) * t ^ 2))
        = (fun t => Real.exp (-(β * ev j) * t ^ 2)) := by
      ext t
      simp only [(Finset.mem_erase.mp hj).1, ite_false, one_mul]
    rw [heq]

/-- Classical equipartition in the canonical ensemble at temperature `T > 0`, with Boltzmann
constant `kB > 0` and inverse temperature `β = 1 / (kB * T)`. Let `K : ℝᵈ → ℝ` be measurable,
with integrable Boltzmann weight and strictly positive partition integral. All base measures
are Lebesgue measure; `Measure.tilted volume (-β * H)` is the canonical measure with density
`exp (-β * H) / Z`, where `Z = ∫ exp (-β * H)`.

For every `a > 0`, the energy `H(q,z) = a * q² + K(z)` has a finite positive partition function.
Its canonical measure is a probability measure, `q` is independent of `z`, and `q` has the
Gaussian law with mean zero and variance `1 / (2 * a * β)`. Its quadratic energy is integrable
and has expectation `1 / (2 * β) = kB * T / 2`.

More generally, for every real symmetric positive-definite `n × n` matrix `A`, the energy
`H(q,z) = qᵀ A q + K(z)` has a finite positive partition function and a canonical probability
measure, and the quadratic energy is integrable with expectation `n / (2 * β) = n * kB * T / 2`.
`Matrix.PosDef` includes symmetry over the reals. Integrability is required of `exp (-β * K)`,
rather than of `K` itself, to express the finite partition-integral condition.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §§39-4, 40-6 and 41-1,
https://www.feynmanlectures.caltech.edu/I_39.html,
https://www.feynmanlectures.caltech.edu/I_40.html,
https://www.feynmanlectures.caltech.edu/I_41.html;
R. Fitzpatrick, *Thermodynamics and Statistical Mechanics*, Ch. 7, "Equipartition Theorem",
Eqs. (7.124)–(7.135), https://farside.ph.utexas.edu/teaching/sm1/Thermalhtml/node82.html;
California Institute of Technology, *Physics 127a*, Lecture 7, "Canonical Ensemble – Simple
Examples", Eqs. (2)–(7), http://crossgroup.caltech.edu/Ph127/a/Lecture_7.pdf;
R. C. Tolman, *The Principles of Statistical Mechanics* (Oxford University Press, 1938), §35,
"The general principle of equipartition", Eqs. (35.5)–(35.6), pp. 95–97 (the general principle
`⟨q_i ∂ε/∂q_i⟩ = kT`, which covers energies with cross terms). -/
public theorem equipartition_quadratic {kB T β : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hβ : β = 1 / (kB * T)) (d : ℕ) (K : (Fin d → ℝ) → ℝ) (hK : Measurable K)
    (hKint : Integrable (fun z => Real.exp (-β * K z)))
    (hKpos : 0 < ∫ z, Real.exp (-β * K z)) :
    (∀ (a : ℝ), 0 < a →
      let H : ℝ × (Fin d → ℝ) → ℝ := fun x => a * x.1 ^ 2 + K x.2
      let Z : ℝ := ∫ x, Real.exp (-β * H x)
      let P : Measure (ℝ × (Fin d → ℝ)) := volume.tilted (fun x => -β * H x)
      Integrable (fun x => Real.exp (-β * H x)) ∧ 0 < Z ∧
      IsProbabilityMeasure P ∧
      IndepFun Prod.fst Prod.snd P ∧
      HasLaw Prod.fst (gaussianReal 0 (1 / (2 * a * β)).toNNReal) P ∧
      Integrable (fun x => a * x.1 ^ 2) P ∧
      (∫ x, a * x.1 ^ 2 ∂P) = 1 / (2 * β) ∧
      1 / (2 * β) = kB * T / 2) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
      let Q : (Fin n → ℝ) → ℝ := fun q => q ⬝ᵥ (A *ᵥ q)
      let H : (Fin n → ℝ) × (Fin d → ℝ) → ℝ := fun x => Q x.1 + K x.2
      let Z : ℝ := ∫ x, Real.exp (-β * H x)
      let P : Measure ((Fin n → ℝ) × (Fin d → ℝ)) :=
        volume.tilted (fun x => -β * H x)
      Integrable (fun x => Real.exp (-β * H x)) ∧ 0 < Z ∧
      IsProbabilityMeasure P ∧ Integrable (fun x => Q x.1) P ∧
      (∫ x, Q x.1 ∂P) = (n : ℝ) / (2 * β) ∧
      (n : ℝ) / (2 * β) = (n : ℝ) * kB * T / 2) := by
  have hβpos : 0 < β := by rw [hβ]; exact one_div_pos.mpr (mul_pos hkB hT)
  have hβ' : β ≠ 0 := hβpos.ne'
  have hkB' : kB ≠ 0 := hkB.ne'
  have hT' : T ≠ 0 := hT.ne'
  have _hK := hK
  constructor
  · intro a ha
    have ha' : a ≠ 0 := ha.ne'
    change Integrable (fun x : ℝ × (Fin d → ℝ) => Real.exp (-β * (a * x.1 ^ 2 + K x.2))) ∧
      0 < (∫ x : ℝ × (Fin d → ℝ), Real.exp (-β * (a * x.1 ^ 2 + K x.2))) ∧
      IsProbabilityMeasure
        (volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))) ∧
      IndepFun Prod.fst Prod.snd
        (volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))) ∧
      HasLaw Prod.fst (gaussianReal 0 (1 / (2 * a * β)).toNNReal)
        (volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))) ∧
      Integrable (fun x : ℝ × (Fin d → ℝ) => a * x.1 ^ 2)
        (volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))) ∧
      (∫ x : ℝ × (Fin d → ℝ), a * x.1 ^ 2
        ∂(volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))))
        = 1 / (2 * β) ∧
      1 / (2 * β) = kB * T / 2
    have hba : (0 : ℝ) < β * a := mul_pos hβpos ha
    have hexp : ∀ q : ℝ, -β * (a * q ^ 2) = -(β * a) * q ^ 2 := fun q => by ring
    have hfq : Integrable (fun q : ℝ => Real.exp (-β * (a * q ^ 2))) := by
      simpa only [hexp] using integrable_exp_neg_mul_sq hba
    have hZq : (∫ q : ℝ, Real.exp (-β * (a * q ^ 2))) = √(π / (β * a)) := by
      simpa only [hexp] using integral_gaussian (β * a)
    have hZqpos : 0 < (∫ q : ℝ, Real.exp (-β * (a * q ^ 2))) := by
      rw [hZq]
      positivity
    have hsplit : (fun x : ℝ × (Fin d → ℝ) => Real.exp (-β * (a * x.1 ^ 2 + K x.2)))
        = (fun z => Real.exp (-β * (a * z.1 ^ 2)) * Real.exp (-β * K z.2)) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    have hZZ : (∫ x : ℝ × (Fin d → ℝ), Real.exp (-β * (a * x.1 ^ 2 + K x.2)))
        = (∫ q : ℝ, Real.exp (-β * (a * q ^ 2)))
          * (∫ z : Fin d → ℝ, Real.exp (-β * K z)) := by
      rw [hsplit, Measure.volume_eq_prod]
      exact integral_prod_mul (fun q : ℝ => Real.exp (-β * (a * q ^ 2)))
        (fun z : Fin d → ℝ => Real.exp (-β * K z))
    have hP : volume.tilted (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))
        = (volume.tilted (fun q : ℝ => -β * (a * q ^ 2))).prod
          (volume.tilted (fun z : Fin d → ℝ => -β * K z)) := by
      rw [Measure.volume_eq_prod, ← tilted_prod hfq hKint]
      refine tilted_congr (ae_of_all _ fun x => ?_)
      dsimp only
      ring
    have hPQ : IsProbabilityMeasure
        (volume.tilted (fun q : ℝ => -β * (a * q ^ 2))) :=
      isProbabilityMeasure_tilted hfq
    have hPR : IsProbabilityMeasure
        (volume.tilted (fun z : Fin d → ℝ => -β * K z)) :=
      isProbabilityMeasure_tilted hKint
    have hQgauss : volume.tilted (fun q : ℝ => -β * (a * q ^ 2))
        = gaussianReal 0 (1 / (2 * a * β)).toNNReal := by
      have heq : (fun q : ℝ => -β * (a * q ^ 2)) = (fun q : ℝ => -(β * a) * q ^ 2) := by
        ext q
        ring
      have hveq : (1 / (2 * a * β)) = 1 / (2 * (β * a)) := by ring
      rw [heq, hveq]
      exact tilted_quadratic_eq_gaussianReal hba
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit, Measure.volume_eq_prod]
      exact hfq.mul_prod hKint
    · rw [hZZ]
      exact mul_pos hZqpos hKpos
    · rw [hP]
      infer_instance
    · rw [hP]
      exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    · have hmap : (volume.tilted
          (fun x : ℝ × (Fin d → ℝ) => -β * (a * x.1 ^ 2 + K x.2))).map Prod.fst
          = gaussianReal 0 (1 / (2 * a * β)).toNNReal := by
        rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
        exact hQgauss
      exact { aemeasurable := measurable_fst.aemeasurable, map_eq := hmap }
    · rw [hP]
      have hRne : (volume.tilted (fun z : Fin d → ℝ => -β * K z)) ≠ 0 := by
        intro h
        have h1 : (volume.tilted (fun z : Fin d → ℝ => -β * K z)) Set.univ = 1 :=
          measure_univ
        rw [h] at h1
        simp at h1
      have hQsf : SFinite (volume.tilted (fun q : ℝ => -β * (a * q ^ 2))) :=
        Measure.withDensity.instSFinite
      have hcomp : Integrable (fun x : ℝ × (Fin d → ℝ) => a * x.1 ^ 2)
          ((volume.tilted (fun q : ℝ => -β * (a * q ^ 2))).prod
            (volume.tilted (fun z : Fin d → ℝ => -β * K z)))
          ↔ Integrable (fun q : ℝ => a * q ^ 2)
            (volume.tilted (fun q : ℝ => -β * (a * q ^ 2))) :=
        Integrable.comp_fst_iff (f := fun q : ℝ => a * q ^ 2) hRne
      rw [hcomp, hQgauss]
      exact (integrable_sq_gaussianReal_zero _).const_mul a
    · have hEF : (∫ x : ℝ × (Fin d → ℝ), a * x.1 ^ 2
          ∂((volume.tilted (fun q : ℝ => -β * (a * q ^ 2))).prod
            (volume.tilted (fun z : Fin d → ℝ => -β * K z))))
          = (volume.tilted (fun z : Fin d → ℝ => -β * K z)).real Set.univ
            • (∫ q : ℝ, a * q ^ 2 ∂(volume.tilted (fun q : ℝ => -β * (a * q ^ 2)))) :=
        integral_fun_fst (fun q : ℝ => a * q ^ 2)
      rw [hP, hEF]
      have hR1 : (volume.tilted (fun z : Fin d → ℝ => -β * K z)).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [hR1, one_smul, hQgauss, integral_const_mul]
      have hvr : (((1 / (2 * a * β)).toNNReal : ℝ≥0) : ℝ) = 1 / (2 * a * β) :=
        Real.coe_toNNReal _ (by positivity)
      rw [integral_sq_gaussianReal_zero, hvr]
      field
    · rw [hβ]
      field
  · intro n A hA
    change Integrable (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
        Real.exp (-β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2))) ∧
      0 < (∫ x : (Fin n → ℝ) × (Fin d → ℝ),
        Real.exp (-β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2))) ∧
      IsProbabilityMeasure (volume.tilted (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
        -β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2))) ∧
      Integrable (fun x : (Fin n → ℝ) × (Fin d → ℝ) => x.1 ⬝ᵥ (A *ᵥ x.1))
        (volume.tilted (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
          -β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2))) ∧
      (∫ x : (Fin n → ℝ) × (Fin d → ℝ), x.1 ⬝ᵥ (A *ᵥ x.1)
        ∂(volume.tilted (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
          -β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2)))) = (n : ℝ) / (2 * β) ∧
      (n : ℝ) / (2 * β) = (n : ℝ) * kB * T / 2
    set U : Matrix (Fin n) (Fin n) ℝ :=
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
    set ev : Fin n → ℝ := hA.isHermitian.eigenvalues with hevdef
    have hevpos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
    have hmap : Measure.map (Matrix.toLin' U) volume
        = (volume : Measure (Fin n → ℝ)) :=
      spectral_volume_map hA
    have hQcont : Continuous (fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q)) :=
      continuous_quadratic A
    have hFmeas : AEStronglyMeasurable
        (fun q : Fin n → ℝ => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))) volume :=
      (Real.continuous_exp.comp (continuous_const.mul hQcont)).aestronglyMeasurable
    have hQint : Integrable
        (fun q : Fin n → ℝ => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))) volume := by
      have hdiag := diagonal_integrable hβpos hevpos
      have htrans := (integrable_comp_toLin' hmap _ hFmeas).mpr
      apply htrans
      have hfun : (fun y : Fin n → ℝ => Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))))
          = (fun y => Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) := by
        ext y
        congr 1
        congr 1
        exact spectral_diagonal hA y
      rw [hfun]
      exact hdiag
    have hZq : (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
        = ∏ i, √(π / (β * ev i)) := by
      have htrans : (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
          = ∫ y : Fin n → ℝ, Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))) :=
        integral_comp_toLin' hmap _ hFmeas
      rw [htrans]
      have hfun : (fun y : Fin n → ℝ => Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))))
          = (fun y => Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) := by
        ext y
        congr 1
        congr 1
        exact spectral_diagonal hA y
      rw [hfun]
      exact diagonal_partition
    have hZqpos : 0 < (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))) := by
      rw [hZq]
      exact Finset.prod_pos (fun i _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos
        (mul_pos hβpos (hevpos i))))
    have hsplit : (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
        Real.exp (-β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2)))
        = (fun z => Real.exp (-β * (z.1 ⬝ᵥ (A *ᵥ z.1))) * Real.exp (-β * K z.2)) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    have hZZ : (∫ x : (Fin n → ℝ) × (Fin d → ℝ),
        Real.exp (-β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2)))
        = (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
          * (∫ z : Fin d → ℝ, Real.exp (-β * K z)) := by
      rw [hsplit, Measure.volume_eq_prod]
      exact integral_prod_mul (fun q : Fin n → ℝ => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
        (fun z : Fin d → ℝ => Real.exp (-β * K z))
    have hP : volume.tilted (fun x : (Fin n → ℝ) × (Fin d → ℝ) =>
        -β * ((x.1 ⬝ᵥ (A *ᵥ x.1)) + K x.2))
        = (volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))).prod
          (volume.tilted (fun z : Fin d → ℝ => -β * K z)) := by
      rw [Measure.volume_eq_prod, ← tilted_prod hQint hKint]
      refine tilted_congr (ae_of_all _ fun x => ?_)
      dsimp only
      ring
    have hPQ : IsProbabilityMeasure
        (volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))) :=
      isProbabilityMeasure_tilted hQint
    have hPR : IsProbabilityMeasure
        (volume.tilted (fun z : Fin d → ℝ => -β * K z)) :=
      isProbabilityMeasure_tilted hKint
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsplit, Measure.volume_eq_prod]
      exact hQint.mul_prod hKint
    · rw [hZZ]
      exact mul_pos hZqpos hKpos
    · rw [hP]
      infer_instance
    · rw [hP]
      have hRne : (volume.tilted (fun z : Fin d → ℝ => -β * K z)) ≠ 0 := by
        intro h
        have h1 : (volume.tilted (fun z : Fin d → ℝ => -β * K z)) Set.univ = 1 :=
          measure_univ
        rw [h] at h1
        simp at h1
      have hQsf : SFinite
          (volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))) :=
        Measure.withDensity.instSFinite
      have hcomp : Integrable (fun x : (Fin n → ℝ) × (Fin d → ℝ) => x.1 ⬝ᵥ (A *ᵥ x.1))
          ((volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))).prod
            (volume.tilted (fun z : Fin d → ℝ => -β * K z)))
          ↔ Integrable (fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q))
            (volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))) :=
        Integrable.comp_fst_iff (f := fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q)) hRne
      rw [hcomp]
      have htilt : Integrable (fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q))
          (volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q))))
          ↔ Integrable (fun q : Fin n → ℝ => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))
            • (q ⬝ᵥ (A *ᵥ q))) volume :=
        integrable_tilted_iff hQint _
      rw [htilt]
      have hGmeas : AEStronglyMeasurable (fun q : Fin n → ℝ =>
          Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))) • (q ⬝ᵥ (A *ᵥ q))) volume := by
        have hsmul : (fun q : Fin n → ℝ => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))
            • (q ⬝ᵥ (A *ᵥ q)))
            = (fun q => Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))) * (q ⬝ᵥ (A *ᵥ q))) := by
          ext q
          rw [smul_eq_mul]
        rw [hsmul]
        exact ((Real.continuous_exp.comp
          (continuous_const.mul hQcont)).mul hQcont).aestronglyMeasurable
      have hdiag_int : Integrable (fun y : Fin n → ℝ => (∑ i, ev i * (y i) ^ 2)
          * Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) volume := by
        have hfun : (fun y : Fin n → ℝ => (∑ i, ev i * (y i) ^ 2)
            * Real.exp (-β * ∑ i, ev i * (y i) ^ 2))
            = (fun y => ∑ i, (ev i * (y i) ^ 2)
              * Real.exp (-β * ∑ j, ev j * (y j) ^ 2)) := by
          ext y
          rw [Finset.sum_mul]
        rw [hfun]
        refine integrable_finsetSum _ (fun i _ => ?_)
        exact diagonal_term_integrable hβpos hevpos i
      have hGtrans : (fun y : Fin n → ℝ => Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y))))
          • (((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))))
          = (fun y => (∑ i, ev i * (y i) ^ 2)
            * Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) := by
        ext y
        have hQy : (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ i, ev i * (y i) ^ 2 :=
          spectral_diagonal hA y
        rw [hQy, smul_eq_mul, mul_comm]
      have hRHS : Integrable (fun y : Fin n → ℝ => Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y))))
          • (((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y))))) volume := by
        rw [hGtrans]
        exact hdiag_int
      exact (integrable_comp_toLin' hmap _ hGmeas).mpr hRHS
    · have hEF : (∫ x : (Fin n → ℝ) × (Fin d → ℝ), x.1 ⬝ᵥ (A *ᵥ x.1)
          ∂((volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))).prod
            (volume.tilted (fun z : Fin d → ℝ => -β * K z))))
          = (volume.tilted (fun z : Fin d → ℝ => -β * K z)).real Set.univ
            • (∫ q : Fin n → ℝ, q ⬝ᵥ (A *ᵥ q)
              ∂(volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q))))) :=
        integral_fun_fst (fun q : Fin n → ℝ => q ⬝ᵥ (A *ᵥ q))
      rw [hP, hEF]
      have hR1 : (volume.tilted (fun z : Fin d → ℝ => -β * K z)).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [hR1, one_smul]
      have htilt : (∫ q : Fin n → ℝ, q ⬝ᵥ (A *ᵥ q)
          ∂(volume.tilted (fun q : Fin n → ℝ => -β * (q ⬝ᵥ (A *ᵥ q)))))
          = ∫ q : Fin n → ℝ, (Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))
            / (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))) • (q ⬝ᵥ (A *ᵥ q)) ∂volume :=
        integral_tilted _ _
      rw [htilt]
      have hrw : (fun q : Fin n → ℝ => (Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))
          / (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))) • (q ⬝ᵥ (A *ᵥ q)))
          = fun q => (∫ q : Fin n → ℝ, Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))⁻¹
            * ((q ⬝ᵥ (A *ᵥ q)) * Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))) := by
        ext q
        rw [smul_eq_mul]
        ring
      rw [hrw, integral_const_mul, hZq]
      have hGmeas' : AEStronglyMeasurable (fun q : Fin n → ℝ =>
          (q ⬝ᵥ (A *ᵥ q)) * Real.exp (-β * (q ⬝ᵥ (A *ᵥ q)))) volume :=
        (hQcont.mul (Real.continuous_exp.comp
          (continuous_const.mul hQcont))).aestronglyMeasurable
      have hM : (∫ q : Fin n → ℝ, (q ⬝ᵥ (A *ᵥ q)) * Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
          = ∑ i, (ev i * (∫ t : ℝ, (t ^ 2) * Real.exp (-(β * ev i) * t ^ 2)))
            * ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)) := by
        have htrans : (∫ q : Fin n → ℝ, (q ⬝ᵥ (A *ᵥ q)) * Real.exp (-β * (q ⬝ᵥ (A *ᵥ q))))
            = ∫ y : Fin n → ℝ, ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))
              * Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))) :=
          integral_comp_toLin' hmap _ hGmeas'
        rw [htrans]
        have hfun : (fun y : Fin n → ℝ => ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))
            * Real.exp (-β * ((U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)))))
            = (fun y => (∑ i, ev i * (y i) ^ 2)
              * Real.exp (-β * ∑ i, ev i * (y i) ^ 2)) := by
          ext y
          have hQy : (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ i, ev i * (y i) ^ 2 :=
            spectral_diagonal hA y
          rw [hQy]
        rw [hfun]
        exact diagonal_moment hβpos hevpos
      rw [hM, Finset.mul_sum]
      have hterm : ∀ i : Fin n, (∏ j, √(π / (β * ev j)))⁻¹
          * ((ev i * (∫ t : ℝ, (t ^ 2) * Real.exp (-(β * ev i) * t ^ 2)))
            * ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)))
          = 1 / (2 * β) := by
        intro i
        have hZi : (∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2)) = √(π / (β * ev i)) :=
          integral_gaussian _
        have hZpos : ∀ j, 0 < (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)) := by
          intro j
          rw [integral_gaussian]
          exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (mul_pos hβpos (hevpos j)))
        have hMi : (∫ t : ℝ, (t ^ 2) * Real.exp (-(β * ev i) * t ^ 2))
            = (∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2)) * (1 / (2 * (β * ev i))) :=
          moment_two_mul (mul_pos hβpos (hevpos i))
        have hprod : (∏ j, √(π / (β * ev j)))
            = (∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2))
              * ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          congr 1
          · exact hZi.symm
          · apply Finset.prod_congr rfl
            intro j _
            exact (integral_gaussian _).symm
        rw [hprod, hMi]
        have hZne : (∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2)) ≠ 0 := (hZpos i).ne'
        have hPne : (∏ j ∈ Finset.univ.erase i,
            (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun j _ => (hZpos j).ne')
        have hevne : ev i ≠ 0 := (hevpos i).ne'
        have hZPne : (∫ x : ℝ, Real.exp (-(β * ev i) * x ^ 2))
            * ∏ j ∈ Finset.univ.erase i, (∫ x : ℝ, Real.exp (-(β * ev j) * x ^ 2)) ≠ 0 :=
          mul_ne_zero hZne hPne
        have h2b : 2 * β ≠ 0 := by positivity
        have h2be : 2 * (β * ev i) ≠ 0 := by positivity
        field
      trans ∑ _ : Fin n, 1 / (2 * β)
      · exact Finset.sum_congr rfl (fun i _ => hterm i)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    · rw [hβ]
      have hkBT : kB * T ≠ 0 := mul_ne_zero hkB' hT'
      field

end MathlibExt.Physics
