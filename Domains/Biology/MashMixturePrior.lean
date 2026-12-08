/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Sequences

/-! # The mash mixture prior and its marginal likelihood

This module proves
`WantedExt.Biology.MashMixturePriorWanted.mash_mixture_prior_and_marginal_likelihood`:
for the multivariate adaptive shrinkage (mash) model, the mixture prior is a probability measure,
each observation covariance `V j = S j * C * S j` and every marginal covariance are positive
definite, integrating the observation density against the prior gives the mixture of marginal
Gaussian densities, the joint density over independent rows is the product of the marginal
densities, and the log-likelihood is concave (its negation convex) on the weight simplex.

Source: S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods
for estimating and testing effects in genomic studies with multiple conditions",
Nature Genetics 51 (2019), 187–195, Online Methods, "Model and fitting", Equations (2)–(5),
and "Estimate pi by maximum likelihood", https://doi.org/10.1038/s41588-018-0268-8.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Domains.Biology.MashMixturePrior

open MeasureTheory ProbabilityTheory MetaMathlibExt
open scoped Matrix

/-- The multivariate Gaussian density is strictly positive for positive definite covariance. -/
private theorem pdf_pos {R : ℕ} (μ x : EuclideanSpace ℝ (Fin R))
    {S : Matrix (Fin R) (Fin R) ℝ} (hS : S.PosDef) :
    0 < multivariateGaussianPDFReal μ S x := by
  unfold multivariateGaussianPDFReal
  refine mul_pos (mul_pos ?_ ?_) (Real.exp_pos _)
  · exact inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
  · exact inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos)

/-- The quadratic form of a matrix, written with the inner product,
is continuous in its argument. -/
private theorem continuous_inner_quad {R : ℕ} {α : Type*} [TopologicalSpace α]
    (S : Matrix (Fin R) (Fin R) ℝ) {d : α → EuclideanSpace ℝ (Fin R)} (hd : Continuous d) :
    Continuous fun t : α => inner ℝ (d t) (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (d t)) :=
  hd.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.comp hd)

/-- The multivariate Gaussian density is jointly continuous in its mean and point arguments. -/
private theorem continuous_pdf_joint {R : ℕ} (S : Matrix (Fin R) (Fin R) ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin R) × EuclideanSpace ℝ (Fin R) =>
      multivariateGaussianPDFReal p.1 S p.2 := by
  unfold multivariateGaussianPDFReal
  simp only [← Matrix.inner_toEuclideanCLM]
  exact (continuous_const.mul continuous_const).mul
    (Real.continuous_exp.comp
      (((continuous_inner_quad S (continuous_snd.sub continuous_fst)).neg).div_const 2))

/-- The multivariate Gaussian density is continuous in its point argument. -/
private theorem continuous_pdf_right {R : ℕ} (μ : EuclideanSpace ℝ (Fin R))
    (S : Matrix (Fin R) (Fin R) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin R) => multivariateGaussianPDFReal μ S x := by
  unfold multivariateGaussianPDFReal
  simp only [← Matrix.inner_toEuclideanCLM]
  exact (continuous_const.mul continuous_const).mul
    (Real.continuous_exp.comp
      (((continuous_inner_quad S (continuous_id.sub continuous_const)).neg).div_const 2))

/-- The multivariate Gaussian density is continuous in its mean argument. -/
private theorem continuous_pdf_left {R : ℕ} (S : Matrix (Fin R) (Fin R) ℝ)
    (x : EuclideanSpace ℝ (Fin R)) :
    Continuous fun b : EuclideanSpace ℝ (Fin R) => multivariateGaussianPDFReal b S x := by
  unfold multivariateGaussianPDFReal
  simp only [← Matrix.inner_toEuclideanCLM]
  exact (continuous_const.mul continuous_const).mul
    (Real.continuous_exp.comp
      (((continuous_inner_quad S (continuous_const.sub continuous_id)).neg).div_const 2))

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
private theorem quad_nonneg {R : ℕ} {M : Matrix (Fin R) (Fin R) ℝ} (hM : M.PosSemidef)
    (u : EuclideanSpace ℝ (Fin R)) :
    0 ≤ inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M u) := by
  have hstar : ∀ x : Fin R → ℝ, star x = x := fun x => funext fun i => star_trivial _
  have h2 : ∀ x : Fin R → ℝ, 0 ≤ x ⬝ᵥ M *ᵥ x := by
    intro x
    have h3 := hM.dotProduct_mulVec_nonneg x
    rwa [hstar x] at h3
  rw [Matrix.inner_toEuclideanCLM]
  exact h2 _

/-- The multivariate Gaussian density is bounded by its normalizing constant. -/
private theorem pdf_le_const {R : ℕ} (y w : EuclideanSpace ℝ (Fin R))
    {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef) :
    multivariateGaussianPDFReal y V w ≤
      ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin R))⁻¹ * (Real.sqrt V.det)⁻¹ := by
  unfold multivariateGaussianPDFReal
  simp only [← Matrix.inner_toEuclideanCLM]
  have h1 : 0 ≤ ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin R))⁻¹ *
      (Real.sqrt V.det)⁻¹ := by positivity
  have hexp : Real.exp
      (-(inner ℝ (w - y) (Matrix.toEuclideanCLM (𝕜 := ℝ) V⁻¹ (w - y))) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hq := quad_nonneg hV.posSemidef.inv (w - y)
    linarith
  have h := mul_le_mul_of_nonneg_left hexp h1
  rwa [mul_one] at h

/-- Translation property of the Gaussian density: centering at `y` and evaluating at `w`
is the same as centering at `0` and evaluating at `w - y`. -/
private theorem pdf_sub {R : ℕ} (y w : EuclideanSpace ℝ (Fin R))
    (V : Matrix (Fin R) (Fin R) ℝ) :
    multivariateGaussianPDFReal 0 V (w - y) = multivariateGaussianPDFReal y V w := by
  unfold multivariateGaussianPDFReal
  rw [sub_zero]

/-- The integral of the observation density against a probability measure is continuous
in the observation point, by dominated convergence with the uniform
normalizing-constant bound. -/
private theorem continuous_parampdf_integral {R : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin R))) [IsProbabilityMeasure μ]
    {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef) :
    Continuous fun w : EuclideanSpace ℝ (Fin R) =>
      ∫ y, multivariateGaussianPDFReal y V w ∂μ := by
  rw [continuous_iff_continuousAt]
  intro w₀
  refine tendsto_nhds_iff_seq_tendsto.mpr fun u hu => ?_
  refine tendsto_integral_of_dominated_convergence
    (fun _ => ((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin R))⁻¹ * (Real.sqrt V.det)⁻¹)
    (fun n => (continuous_pdf_left V (u n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (pdf_pos y (u n) hV))]
    exact pdf_le_const y (u n) hV
  · filter_upwards with y
    exact ((continuous_pdf_right y V).tendsto w₀).comp hu

/-- Convolution of two multivariate Gaussians is Gaussian with summed mean and covariance. -/
private theorem gaussian_conv {R : ℕ} {μ ν : EuclideanSpace ℝ (Fin R)}
    {S T : Matrix (Fin R) (Fin R) ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (multivariateGaussian μ S).conv (multivariateGaussian ν T)
      = multivariateGaussian (μ + ν) (S + T) := by
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_conv, charFun_multivariateGaussian hS, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian (hS.add hT), ← Complex.exp_add]
  congr 1
  simp only [inner_add_right, Matrix.add_mulVec, dotProduct_add]
  push_cast
  ring

/-- The observation covariance `S * C * S` is positive definite for positive standard
errors and a positive definite correlation matrix. -/
private theorem posDef_V {R : ℕ} {s : Fin R → ℝ} (hs : ∀ r, 0 < s r)
    {C : Matrix (Fin R) (Fin R) ℝ} (hC : C.PosDef) :
    (Matrix.diagonal s * C * Matrix.diagonal s).PosDef := by
  have hS : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
    simp
  have hpsd : (Matrix.diagonal s * C * Matrix.diagonal s).PosSemidef := by
    have h := hC.posSemidef.mul_mul_conjTranspose_same (Matrix.diagonal s)
    rwa [hS] at h
  rw [hpsd.posDef_iff_det_ne_zero, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  refine ne_of_gt (mul_pos (mul_pos (Finset.prod_pos fun r _ => hs r) hC.det_pos)
    (Finset.prod_pos fun r _ => hs r))

/-- Each marginal covariance `ω • U + V` is positive definite. -/
private theorem posDef_cov_add_V {R K L : ℕ} {U : Fin K → Matrix (Fin R) (Fin R) ℝ}
    (hU : ∀ k, (U k).PosSemidef) {ω : Fin L → ℝ} (hω_pos : ∀ l, 0 < ω l)
    {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef) (p : Fin K × Fin L) :
    (ω p.2 • U p.1 + V).PosDef := by
  rw [add_comm (ω p.2 • U p.1) V]
  exact hV.add_posSemidef ((hU p.1).smul (le_of_lt (hω_pos p.2)))

/-- Convolution against a Gaussian with positive definite covariance has the
convolution-integral density. -/
private theorem conv_withDensity {R : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin R)))
    [IsProbabilityMeasure μ] {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef) :
    μ.conv (multivariateGaussian 0 V)
      = volume.withDensity fun w =>
        ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w) ∂μ := by
  have hν : multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) V =
      volume.withDensity fun z => ENNReal.ofReal (multivariateGaussianPDFReal 0 V z) :=
    multivariateGaussian_eq_withDensity 0 hV
  have hmeas_g : Measurable fun z : EuclideanSpace ℝ (Fin R) =>
      ENNReal.ofReal (multivariateGaussianPDFReal 0 V z) :=
    ENNReal.measurable_ofReal.comp (continuous_pdf_right 0 V).measurable
  have hmeas_joint : Measurable fun p : EuclideanSpace ℝ (Fin R) × EuclideanSpace ℝ (Fin R) =>
      ENNReal.ofReal (multivariateGaussianPDFReal p.1 V p.2) :=
    ENNReal.measurable_ofReal.comp (continuous_pdf_joint V).measurable
  have step1 : ∀ x : EuclideanSpace ℝ (Fin R),
      ∀ f : EuclideanSpace ℝ (Fin R) → ENNReal, Measurable f →
      (∫⁻ y, f (x + y) ∂(volume.withDensity fun z =>
        ENNReal.ofReal (multivariateGaussianPDFReal 0 V z)))
      = ∫⁻ w, ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w ∂volume := by
    intro x f hf
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_g
      (show Measurable fun y => f (x + y) from hf.comp (measurable_const_add x))]
    simp only [Pi.mul_apply]
    have hF : ∀ a : EuclideanSpace ℝ (Fin R),
        ENNReal.ofReal (multivariateGaussianPDFReal 0 V a) * f (x + a)
        = (fun w => ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w) (x + a) := by
      intro a
      have hsub := pdf_sub x (x + a) V
      rw [add_sub_cancel_left] at hsub
      simp only [hsub]
    have hFeq : (fun a => ENNReal.ofReal (multivariateGaussianPDFReal 0 V a) * f (x + a))
        = fun a => (fun w => ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w)
          (x + a) := funext hF
    rw [hFeq]
    exact lintegral_add_left_eq_self
      (fun w => ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w) x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [hν, Measure.lintegral_conv hf]
  simp_rw [step1 _ _ hf]
  have hswap : AEMeasurable (Function.uncurry fun x w =>
      ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w) (μ.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact hmeas_joint.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hswap]
  have hfactor : ∀ w : EuclideanSpace ℝ (Fin R),
      (∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w ∂μ)
      = f w * ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal x V w) ∂μ := by
    intro w
    have hmw : Measurable fun x : EuclideanSpace ℝ (Fin R) =>
        ENNReal.ofReal (multivariateGaussianPDFReal x V w) :=
      ENNReal.measurable_ofReal.comp (continuous_pdf_left V w).measurable
    have hcomm : (fun x => ENNReal.ofReal (multivariateGaussianPDFReal x V w) * f w)
        = fun x => f w * ENNReal.ofReal (multivariateGaussianPDFReal x V w) :=
      funext fun x => mul_comm _ _
    rw [hcomm, lintegral_const_mul _ hmw]
  simp_rw [hfactor]
  have hmeasF : Measurable fun w : EuclideanSpace ℝ (Fin R) =>
      ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w) ∂μ :=
    Measurable.lintegral_prod_left (f := fun x w =>
      ENNReal.ofReal (multivariateGaussianPDFReal x V w)) hmeas_joint
  rw [lintegral_withDensity_eq_lintegral_mul _ hmeasF hf]
  refine lintegral_congr_ae ?_
  filter_upwards with w
  rw [Pi.mul_apply]
  exact mul_comm _ _

/-- For one mixture component, the observation density is integrable against the prior
component and integrating it gives the marginal Gaussian density. -/
private theorem integral_pdf_marginal {R : ℕ} {S V : Matrix (Fin R) (Fin R) ℝ}
    (hS : S.PosSemidef) (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin R)) :
    Integrable (fun b => multivariateGaussianPDFReal b V x)
        (multivariateGaussian 0 S) ∧
    (∫ b, multivariateGaussianPDFReal b V x ∂(multivariateGaussian 0 S))
      = multivariateGaussianPDFReal 0 (S + V) x := by
  have hSV : (S + V).PosDef := by
    rw [add_comm S V]
    exact hV.add_posSemidef hS
  have hconv : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S).conv
      (multivariateGaussian 0 V) = multivariateGaussian 0 (S + V) := by
    have h := gaussian_conv (μ := (0 : EuclideanSpace ℝ (Fin R))) (ν := 0) hS hV.posSemidef
    rwa [add_zero] at h
  have hF := conv_withDensity (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S) hV
  have hG : multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (S + V) =
      volume.withDensity fun w => ENNReal.ofReal (multivariateGaussianPDFReal 0 (S + V) w) :=
    multivariateGaussian_eq_withDensity 0 hSV
  have hEq : volume.withDensity (fun w => ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S))
      = volume.withDensity fun w => ENNReal.ofReal (multivariateGaussianPDFReal 0 (S + V) w) := by
    rw [← hF, hconv, hG]
  have hInt : ∀ w : EuclideanSpace ℝ (Fin R),
      Integrable (fun y => multivariateGaussianPDFReal y V w)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S) := by
    intro w
    refine Integrable.mono' (integrable_const
      (((Real.sqrt (2 * Real.pi)) ^ Fintype.card (Fin R))⁻¹ * (Real.sqrt V.det)⁻¹))
      (continuous_pdf_left V w).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (pdf_pos y w hV))]
    exact pdf_le_const y w hV
  have hcontF : Continuous fun w => ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S) := by
    have heq : (fun w => ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w)
        ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S))
        = ENNReal.ofReal ∘ (fun w => ∫ y, multivariateGaussianPDFReal y V w
          ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S)) := by
      funext w
      exact (ofReal_integral_eq_lintegral_ofReal (hInt w)
        (ae_of_all _ fun y => le_of_lt (pdf_pos y w hV))).symm
    rw [heq]
    exact ENNReal.continuous_ofReal.comp
      (continuous_parampdf_integral (multivariateGaussian 0 S) hV)
  have hcontG : Continuous fun w : EuclideanSpace ℝ (Fin R) =>
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (S + V) w) :=
    ENNReal.continuous_ofReal.comp (continuous_pdf_right 0 (S + V))
  have hae : (fun w => ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) S)) =ᵐ[volume]
      (fun w => ENNReal.ofReal (multivariateGaussianPDFReal 0 (S + V) w)) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hcontF.measurable hcontG.measurable
      (fun s hs _ => by rw [← withDensity_apply _ hs, ← withDensity_apply _ hs, hEq])
  have hval := congrFun ((Continuous.ae_eq_iff_eq volume hcontF hcontG).mp hae) x
  refine ⟨hInt x, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => le_of_lt (pdf_pos y x hV))
    (hInt x).1, hval, ENNReal.toReal_ofReal (le_of_lt (pdf_pos 0 x hSV))]

/-- The mash mixture prior is a probability measure. -/
private theorem isProbability_prior {K L R : ℕ} (U : Fin K → Matrix (Fin R) (Fin R) ℝ)
    (ω : Fin L → ℝ) (π : Convexity.StdSimplex ℝ (Fin K × Fin L)) :
    IsProbabilityMeasure
      (∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)) := by
  refine ⟨?_⟩
  have h1 : (∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) •
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)) Set.univ
      = ∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) := by simp
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg
    (fun p _ => Convexity.StdSimplex.weights_nonneg p)]
  rw [Convexity.StdSimplex.total_of_fintype, ENNReal.ofReal_one]

/-- The observation density is integrable against the mixture prior, with integral
the mixture of marginal densities. -/
private theorem integral_pdf_prior {R K L : ℕ}
    (U : Fin K → Matrix (Fin R) (Fin R) ℝ) (hU : ∀ k, (U k).PosSemidef)
    (ω : Fin L → ℝ) (hω_pos : ∀ l, 0 < ω l)
    (π : Convexity.StdSimplex ℝ (Fin K × Fin L))
    {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef)
    (x : EuclideanSpace ℝ (Fin R)) :
    Integrable (fun b => multivariateGaussianPDFReal b V x)
        (∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) •
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)) ∧
    (∫ b, multivariateGaussianPDFReal b V x ∂(∑ p : Fin K × Fin L,
        ENNReal.ofReal (π.weights p) •
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)))
      = ∑ p : Fin K × Fin L, π.weights p *
        multivariateGaussianPDFReal 0 (ω p.2 • U p.1 + V) x := by
  have hcov : ∀ p : Fin K × Fin L, (ω p.2 • U p.1).PosSemidef :=
    fun p => (hU p.1).smul (le_of_lt (hω_pos p.2))
  have hInt : ∀ p : Fin K × Fin L, Integrable (fun b => multivariateGaussianPDFReal b V x)
      (ENNReal.ofReal (π.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)) := by
    intro p
    exact ((integral_pdf_marginal (hcov p) hV x).1).smul_measure ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr (fun p _ => hInt p), ?_⟩
  rw [integral_finsetSum_measure (fun p _ => hInt p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure]
  have hval := (integral_pdf_marginal (hcov p) hV x).2
  rw [hval, ENNReal.toReal_ofReal (Convexity.StdSimplex.weights_nonneg p), smul_eq_mul]

/-- The convolved mixture prior has the mixture-of-marginals density. -/
private theorem marginal_withDensity {R K L : ℕ}
    (U : Fin K → Matrix (Fin R) (Fin R) ℝ) (hU : ∀ k, (U k).PosSemidef)
    (ω : Fin L → ℝ) (hω_pos : ∀ l, 0 < ω l)
    (π : Convexity.StdSimplex ℝ (Fin K × Fin L))
    {V : Matrix (Fin R) (Fin R) ℝ} (hV : V.PosDef) :
    (∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)).conv
        (multivariateGaussian 0 V)
      = volume.withDensity fun x => ENNReal.ofReal
        (∑ p : Fin K × Fin L, π.weights p *
          multivariateGaussianPDFReal 0 (ω p.2 • U p.1 + V) x) := by
  have hprior := isProbability_prior U ω π
  rw [conv_withDensity _ hV]
  congr 1
  funext w
  rw [lintegral_finsetSum_measure]
  have hterm : ∀ p : Fin K × Fin L,
      (∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal y V w) ∂(ENNReal.ofReal (π.weights p) •
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin R)) (ω p.2 • U p.1)))
      = ENNReal.ofReal (π.weights p *
        multivariateGaussianPDFReal 0 (ω p.2 • U p.1 + V) w) := by
    intro p
    have hcov : (ω p.2 • U p.1).PosSemidef := (hU p.1).smul (le_of_lt (hω_pos p.2))
    have hI := (integral_pdf_marginal hcov hV w).1
    have hval := (integral_pdf_marginal hcov hV w).2
    rw [lintegral_smul_measure, smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun y => le_of_lt (pdf_pos y w hV)), hval,
      ENNReal.ofReal_mul (Convexity.StdSimplex.weights_nonneg p)]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg
    (Convexity.StdSimplex.weights_nonneg p)
    (le_of_lt (pdf_pos 0 w (posDef_cov_add_V hU hω_pos hV p))))]

/-- The Lebesgue integral over a finite product measure of a product of nonnegative
densities is the product of the integrals. -/
private theorem lintegral_pi_ofReal_prod {J R : ℕ}
    (d : Fin J → EuclideanSpace ℝ (Fin R) → ℝ)
    (hnn : ∀ j y, 0 ≤ d j y) (hint : ∀ j, Integrable (d j) volume) :
    ∫⁻ x, ∏ j, ENNReal.ofReal (d j (x j)) ∂(Measure.pi fun _ : Fin J =>
      (volume : Measure (EuclideanSpace ℝ (Fin R))))
      = ∏ j, ∫⁻ y, ENNReal.ofReal (d j y) ∂volume := by
  have hprod_nn : ∀ x : Fin J → EuclideanSpace ℝ (Fin R), 0 ≤ ∏ j, d j (x j) :=
    fun x => Finset.prod_nonneg (fun j _ => hnn j _)
  have hprod_int : Integrable (fun x : Fin J → EuclideanSpace ℝ (Fin R) => ∏ j, d j (x j))
      (Measure.pi fun _ : Fin J => (volume : Measure (EuclideanSpace ℝ (Fin R)))) :=
    Integrable.fintype_prod hint
  have e1 : (∫⁻ x, ∏ j, ENNReal.ofReal (d j (x j)) ∂(Measure.pi fun _ : Fin J =>
      (volume : Measure (EuclideanSpace ℝ (Fin R)))))
      = ENNReal.ofReal (∫ x, ∏ j, d j (x j) ∂(Measure.pi fun _ : Fin J =>
        (volume : Measure (EuclideanSpace ℝ (Fin R))))) := by
    have hrewrite : (fun x : Fin J → EuclideanSpace ℝ (Fin R) =>
        ∏ j, ENNReal.ofReal (d j (x j)))
        = fun x => ENNReal.ofReal (∏ j, d j (x j)) := by
      funext x
      exact (ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn j _)).symm
    rw [hrewrite]
    exact (ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ hprod_nn)).symm
  rw [e1, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg_of_ae (ae_of_all _ (hnn j)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ (hnn j))

/-- A product of measures with densities has the product density. -/
private theorem pi_withDensity_prod {J R : ℕ}
    (mρ : Fin J → Measure (EuclideanSpace ℝ (Fin R)))
    [hprob : ∀ j, IsProbabilityMeasure (mρ j)]
    (d : Fin J → EuclideanSpace ℝ (Fin R) → ℝ)
    (hd : ∀ j, Measurable (d j))
    (hnn : ∀ j x, 0 ≤ d j x)
    (heq : ∀ j, mρ j = volume.withDensity fun x => ENNReal.ofReal (d j x)) :
    Measure.pi mρ = (Measure.pi fun _ : Fin J =>
      (volume : Measure (EuclideanSpace ℝ (Fin R)))).withDensity
        (fun x => ENNReal.ofReal (∏ j, d j (x j))) := by
  have hint_d : ∀ j, Integrable (d j) volume := by
    intro j
    rw [← lintegral_ofReal_ne_top_iff_integrable ((hd j).aestronglyMeasurable)
      (ae_of_all _ (hnn j))]
    have h1 : (∫⁻ a, ENNReal.ofReal (d j a) ∂volume) = 1 := by
      have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin R)) => μ Set.univ) (heq j)
      rw [(hprob j).measure_univ, withDensity_apply _ MeasurableSet.univ,
        ← lintegral_indicator MeasurableSet.univ, Set.indicator_univ] at h
      exact h.symm
    rw [h1]
    exact ENNReal.one_ne_top
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox]
  have hprod : ∀ x : Fin J → EuclideanSpace ℝ (Fin R),
      ENNReal.ofReal (∏ j, d j (x j)) = ∏ j, ENNReal.ofReal (d j (x j)) :=
    fun x => ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn j _)
  simp_rw [hprod, ← lintegral_indicator hbox]
  have hfact : ∀ x : Fin J → EuclideanSpace ℝ (Fin R),
      (Set.pi Set.univ s).indicator (fun x => ∏ j, ENNReal.ofReal (d j (x j))) x
      = ∏ j, (s j).indicator (fun y => ENNReal.ofReal (d j y)) (x j) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem ((Set.mem_univ_pi.mp hx) j)]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      obtain ⟨j, hnj⟩ := not_forall.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j)
        (Set.indicator_of_notMem hnj (fun y => ENNReal.ofReal (d j y)))).symm
  simp_rw [hfact]
  have hcomp : ∀ j (y : EuclideanSpace ℝ (Fin R)),
      (s j).indicator (fun y => ENNReal.ofReal (d j y)) y
      = ENNReal.ofReal ((s j).indicator (d j) y) := by
    intro j y
    by_cases hy : y ∈ s j
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hcomp]
  have hbridge := lintegral_pi_ofReal_prod (fun j => (s j).indicator (d j))
    (fun j y => by
      by_cases hy : y ∈ s j
      · rw [Set.indicator_of_mem hy]; exact hnn j y
      · simp [Set.indicator_of_notMem hy])
    (fun j => Integrable.indicator (hint_d j) (hs j))
  rw [hbridge]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [heq j, withDensity_apply _ (hs j), ← lintegral_indicator (hs j)]
  simp_rw [hcomp]

/-- A mixture of positive values with simplex weights is positive. -/
private theorem density_pos {K L : ℕ} (w : Fin K × Fin L → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) (a : Fin K × Fin L → ℝ) (ha : ∀ p, 0 < a p) :
    0 < ∑ p, w p * a p := by
  obtain ⟨p₀, _, hwpos⟩ : ∃ p₀ ∈ (Finset.univ : Finset (Fin K × Fin L)), 0 < w p₀ := by
    have hne : ∑ p : Fin K × Fin L, w p ≠ 0 := by rw [hw1]; exact one_ne_zero
    obtain ⟨p₀, hp₀, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨p₀, hp₀, lt_of_le_of_ne' (hw0 p₀) hne0⟩
  calc 0 < w p₀ * a p₀ := mul_pos hwpos (ha p₀)
    _ ≤ ∑ p, w p * a p :=
        Finset.single_le_sum (fun p _ => mul_nonneg (hw0 p) (le_of_lt (ha p)))
          (Finset.mem_univ p₀)

/-- The weight simplex, as a set of functions, is convex. -/
private theorem convex_simplex_weights {K L : ℕ} :
    Convex ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p) := by
  have hrange : (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p)
      = Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) => ⇑w.weights := rfl
  rw [hrange, Convexity.StdSimplex.range_toFun_comp_weights]
  refine Convex.inter (convex_iInter fun p => ?_) ?_
  · have hset : {s : Fin K × Fin L → ℝ | 0 ≤ s p}
        = ⇑(LinearMap.proj p : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ) ⁻¹' Set.Ici 0 := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, LinearMap.proj_apply]
    rw [hset]
    exact (convex_Ici 0).linear_preimage
      (LinearMap.proj p : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ)
  · set G : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ :=
        ∑ i : Fin K × Fin L, (LinearMap.proj i : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ) with hGdef
    have hG : ∀ s : Fin K × Fin L → ℝ, G s = ∑ i, s i := by
      intro s
      rw [hGdef, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.proj_apply]
    have hset : {s : Fin K × Fin L → ℝ | ∑ i, s i = 1} = ⇑G ⁻¹' {1} := by
      ext s
      simp [hG s]
    rw [hset]
    exact (convex_singleton 1).linear_preimage G

/-- The log of one row's marginal density is concave in the weights. -/
private theorem concaveOn_log_density {K L : ℕ}
    (a : Fin K × Fin L → ℝ) (ha : ∀ p, 0 < a p) :
    ConcaveOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p)
      (fun w : Fin K × Fin L → ℝ => Real.log (∑ p, w p * a p)) := by
  set A : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ :=
    ∑ p : Fin K × Fin L, (a p) • (LinearMap.proj p : (Fin K × Fin L → ℝ) →ₗ[ℝ] ℝ) with hA
  have hAw : ∀ w : Fin K × Fin L → ℝ, A w = ∑ p, w p * a p := by
    intro w
    rw [hA, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hfun : (fun w : Fin K × Fin L → ℝ => Real.log (∑ p, w p * a p))
      = Real.log ∘ ⇑A.toAffineMap := by
    funext w
    simp only [Function.comp_apply, LinearMap.coe_toAffineMap]
    rw [← hAw w]
  rw [hfun]
  refine ConcaveOn.subset
    (ConcaveOn.comp_affineMap A.toAffineMap strictConcaveOn_log_Ioi.concaveOn) ?_
    convex_simplex_weights
  intro w hw
  obtain ⟨π, rfl⟩ := hw
  change 0 < A fun p => π.weights p
  rw [hAw]
  exact density_pos _ (fun p => Convexity.StdSimplex.weights_nonneg p)
    (Convexity.StdSimplex.total_of_fintype π) _ ha

/-- The log-likelihood is concave and its negation convex on the weight simplex. -/
private theorem concaveOn_log_likelihood {J R K L : ℕ}
    (M : Fin J → Fin K × Fin L → Matrix (Fin R) (Fin R) ℝ)
    (hM : ∀ j p, (M j p).PosDef)
    (x : Fin J → EuclideanSpace ℝ (Fin R)) :
    ConcaveOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p)
      (fun w : Fin K × Fin L → ℝ => Real.log
        (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j))) ∧
    ConvexOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p)
      (fun w : Fin K × Fin L → ℝ => -Real.log
        (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j))) := by
  have hsum : ∀ t : Finset (Fin J), ConcaveOn ℝ (Set.range fun w :
      Convexity.StdSimplex ℝ (Fin K × Fin L) => fun p => w.weights p)
      (fun w : Fin K × Fin L → ℝ => ∑ j ∈ t, Real.log
        (∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j))) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · have hempty : (fun w : Fin K × Fin L → ℝ => ∑ j ∈ (∅ : Finset (Fin J)), Real.log
          (∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)))
          = fun _ => (0 : ℝ) := by funext w; simp
      rw [hempty]
      exact concaveOn_const 0 convex_simplex_weights
    · intro a s has ih
      have hdecomp : (fun w : Fin K × Fin L → ℝ => ∑ j ∈ insert a s, Real.log
          (∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)))
          = (fun w : Fin K × Fin L → ℝ => Real.log
            (∑ p, w p * multivariateGaussianPDFReal 0 (M a p) (x a)))
            + fun w : Fin K × Fin L → ℝ => ∑ j ∈ s, Real.log
              (∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)) := by
        funext w
        simp only [Finset.sum_insert has, Pi.add_apply]
      rw [hdecomp]
      exact (concaveOn_log_density (fun p => multivariateGaussianPDFReal 0 (M a p) (x a))
        (fun p => pdf_pos 0 (x a) (hM a p))).add ih
  have hfull := hsum Finset.univ
  have htransfer : Set.EqOn
      (fun w : Fin K × Fin L → ℝ => ∑ j ∈ (Finset.univ : Finset (Fin J)), Real.log
        (∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)))
      (fun w : Fin K × Fin L → ℝ => Real.log
        (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)))
      (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) => fun p => w.weights p) := by
    intro w hw
    obtain ⟨π, rfl⟩ := hw
    simp only []
    rw [Real.log_prod (fun j _ => ne_of_gt (density_pos _
      (fun p => Convexity.StdSimplex.weights_nonneg p)
      (Convexity.StdSimplex.total_of_fintype π) _
      (fun p => pdf_pos 0 (x j) (hM j p))))]
  have hconc : ConcaveOn ℝ (Set.range fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) =>
      fun p => w.weights p)
      (fun w : Fin K × Fin L → ℝ => Real.log
        (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j))) :=
    ConcaveOn.congr hfull htransfer
  refine ⟨hconc, ?_⟩
  have hneg : (fun w : Fin K × Fin L → ℝ => -Real.log
      (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j)))
      = -(fun w : Fin K × Fin L → ℝ => Real.log
        (∏ j, ∑ p, w p * multivariateGaussianPDFReal 0 (M j p) (x j))) := rfl
  rw [hneg]
  exact hconc.neg

/-- The multivariate adaptive shrinkage (mash) model has observation law
`N(b_j, V_j)`, where `V_j = S_j C S_j` and `S_j` contains the positive standard errors.
For a positive definite correlation matrix `C`, positive semidefinite sharing covariances
`U_k`, a strictly decreasing positive finite scale grid, and nonnegative mixture weights
summing to one, its prior is the probability measure
`sum_(k,l) pi_(k,l) N(0, omega_l U_k)`. Prior components may be singular.

Independent Gaussian measurement error is represented by convolution with `N(0, V_j)`.
Integrating the observation density against the prior gives
`sum_(k,l) pi_(k,l) N(x; 0, omega_l U_k + V_j)`, and all these marginal covariances are
positive definite. Under independent rows, the joint density is the product of these
marginal densities. Any bijection from `Fin (K * L)` to the component pairs gives the
single-index likelihood formula. Its logarithm is concave on the weight simplex, so
its negative is convex. The marginal-density product requires no row independence;
with dependent rows it is interpreted as a composite likelihood.

The numbers of rows, conditions, sharing patterns, and scales are positive and finite,
as in the source's indexing. Covariance fitting, canonical matrices, covariance
standardization, grid construction, and estimation of `C` are construction context.

Source: S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods
for estimating and testing effects in genomic studies with multiple conditions",
Nature Genetics 51 (2019), 187–195, Online Methods, "Model and fitting", Equations (2)–(5),
and "Estimate pi by maximum likelihood", https://doi.org/10.1038/s41588-018-0268-8. -/
public theorem mash_mixture_prior_and_marginal_likelihood
    (J R K L : ℕ) (hJ : 0 < J) (hR : 0 < R) (hK : 0 < K) (hL : 0 < L)
    (s : Fin J → Fin R → ℝ) (hs : ∀ j r, 0 < s j r)
    (C : Matrix (Fin R) (Fin R) ℝ) (hC : C.PosDef) (hC_diag : ∀ r, C r r = 1)
    (U : Fin K → Matrix (Fin R) (Fin R) ℝ) (hU : ∀ k, (U k).PosSemidef)
    (ω : Fin L → ℝ) (hω_pos : ∀ l, 0 < ω l) (hω_order : StrictAnti ω)
    (π : Convexity.StdSimplex ℝ (Fin K × Fin L)) :
    let S := fun j => Matrix.diagonal (s j)
    let V := fun j => S j * C * S j
    let cov := fun p : Fin K × Fin L => ω p.2 • U p.1
    let prior : Measure (EuclideanSpace ℝ (Fin R)) :=
      ∑ p : Fin K × Fin L, ENNReal.ofReal (π.weights p) • multivariateGaussian 0 (cov p)
    let marginal := fun j => prior.conv (multivariateGaussian 0 (V j))
    let density := fun (w : Fin K × Fin L → ℝ) j (x : EuclideanSpace ℝ (Fin R)) =>
      ∑ p : Fin K × Fin L, w p * multivariateGaussianPDFReal 0 (cov p + V j) x
    let likelihood := fun w (x : Fin J → EuclideanSpace ℝ (Fin R)) =>
      ∏ j, density w j (x j)
    let simplex := Set.range
      (fun w : Convexity.StdSimplex ℝ (Fin K × Fin L) => fun p => w.weights p)
    IsProbabilityMeasure prior ∧
      (∀ j, (V j).PosDef ∧
        (∀ p, (cov p + V j).PosDef) ∧
        (∀ b : EuclideanSpace ℝ (Fin R),
          multivariateGaussian b (V j) = volume.withDensity
            (fun x => ENNReal.ofReal (multivariateGaussianPDFReal b (V j) x))) ∧
        (∀ x : EuclideanSpace ℝ (Fin R),
          Integrable (fun b => multivariateGaussianPDFReal b (V j) x) prior ∧
          (∫ b, multivariateGaussianPDFReal b (V j) x ∂prior) = density π.weights j x) ∧
        marginal j = volume.withDensity (fun x => ENNReal.ofReal (density π.weights j x))) ∧
      Measure.pi marginal = (Measure.pi fun _ : Fin J =>
        (volume : Measure (EuclideanSpace ℝ (Fin R)))).withDensity
          (fun x => ENNReal.ofReal (likelihood π.weights x)) ∧
      (∀ (e : Fin (K * L) ≃ Fin K × Fin L) (x : Fin J → EuclideanSpace ℝ (Fin R)),
        likelihood π.weights x = ∏ j, ∑ p : Fin (K * L),
          π.weights (e p) * multivariateGaussianPDFReal 0 (cov (e p) + V j) (x j)) ∧
      (∀ x : Fin J → EuclideanSpace ℝ (Fin R),
        0 < likelihood π.weights x ∧
        likelihood π.weights x =
          ∏ j, ∫ b, multivariateGaussianPDFReal b (V j) (x j) ∂prior) ∧
      (∀ x : Fin J → EuclideanSpace ℝ (Fin R),
        ConcaveOn ℝ simplex (fun w => Real.log (likelihood w x)) ∧
        ConvexOn ℝ simplex (fun w => -Real.log (likelihood w x)))
    := by
  intro S V cov prior marginal density likelihood simplex
  have _ := hJ
  have _ := hR
  have _ := hK
  have _ := hL
  have _ := hC_diag
  have _ := hω_order
  have hV : ∀ j, (V j).PosDef := fun j => posDef_V (hs j) hC
  have hprior := isProbability_prior U ω π
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isProbability_prior U ω π
  · intro j
    refine ⟨hV j, ?_, ?_, ?_, ?_⟩
    · intro p
      exact posDef_cov_add_V hU hω_pos (hV j) p
    · intro b
      exact multivariateGaussian_eq_withDensity b (hV j)
    · intro x
      exact integral_pdf_prior U hU ω hω_pos π (hV j) x
    · exact marginal_withDensity U hU ω hω_pos π (hV j)
  · have hmarg_prob : ∀ j, IsProbabilityMeasure (marginal j) := by
      intro j
      change IsProbabilityMeasure (prior.conv (multivariateGaussian 0 (V j)))
      infer_instance
    have hd : ∀ j, Measurable (fun x : EuclideanSpace ℝ (Fin R) => density π.weights j x) := by
      intro j
      have hdeq : (fun x : EuclideanSpace ℝ (Fin R) => density π.weights j x)
          = fun x => ∑ p : Fin K × Fin L, π.weights p *
            multivariateGaussianPDFReal 0 (cov p + V j) x := rfl
      rw [hdeq]
      exact Finset.measurable_sum _ fun p _ =>
        measurable_const.mul (continuous_pdf_right 0 _).measurable
    have hnn : ∀ j (x : EuclideanSpace ℝ (Fin R)), 0 ≤ density π.weights j x := by
      intro j x
      change 0 ≤ ∑ p : Fin K × Fin L, π.weights p *
        multivariateGaussianPDFReal 0 (cov p + V j) x
      exact Finset.sum_nonneg fun p _ => mul_nonneg
        (Convexity.StdSimplex.weights_nonneg p)
        (le_of_lt (pdf_pos 0 x (posDef_cov_add_V hU hω_pos (hV j) p)))
    have heq : ∀ j, marginal j = volume.withDensity fun x =>
        ENNReal.ofReal (density π.weights j x) :=
      fun j => marginal_withDensity U hU ω hω_pos π (hV j)
    exact pi_withDensity_prod marginal (fun j x => density π.weights j x) hd hnn heq
  · intro e x
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (Equiv.sum_comp e (fun p => π.weights p *
      multivariateGaussianPDFReal 0 (cov p + V j) (x j))).symm
  · intro x
    refine ⟨?_, ?_⟩
    · have hlik : likelihood π.weights x = ∏ j, ∑ p : Fin K × Fin L, π.weights p *
          multivariateGaussianPDFReal 0 (cov p + V j) (x j) := rfl
      rw [hlik]
      refine Finset.prod_pos fun j _ => ?_
      exact density_pos _ (fun p => Convexity.StdSimplex.weights_nonneg p)
        (Convexity.StdSimplex.total_of_fintype π) _
        (fun p => pdf_pos 0 (x j) (posDef_cov_add_V hU hω_pos (hV j) p))
    · have hlik : likelihood π.weights x = ∏ j, ∑ p : Fin K × Fin L, π.weights p *
          multivariateGaussianPDFReal 0 (cov p + V j) (x j) := rfl
      rw [hlik]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact ((integral_pdf_prior U hU ω hω_pos π (hV j) (x j)).2).symm
  · intro x
    exact concaveOn_log_likelihood (fun j p => cov p + V j)
      (fun j p => posDef_cov_add_V hU hω_pos (hV j) p) x

end Domains.Biology.MashMixturePrior
