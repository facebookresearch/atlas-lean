/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MixedModel
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Kernel.Composition.WithDensity
import MathlibExt.Probability.Distributions.GammaLIntegral
import MathlibExt.Probability.Distributions.GaussianDensity

/-!
# BayesA and BayesB marker-effect priors

The scaled inverse chi-square law, the BayesA/BayesB variance prior with its spike at zero, the
segment and marker-effect priors of a genomic regression, the residual and response laws, and the
single-segment updates of the samplers: the variance conditional, the effect conditional, the
alternating Gibbs step, and the collapsed independence Metropolis–Hastings step. The response law
of one segment at a fixed variance is an instance of the mixed-model response law.

The proof factors the joint density in both orders on the continuous slab and handles the atom
separately. Reweighting by the likelihood changes the effect marginal but not the conditional
variance given effects. Symmetry of the accepted probability flow gives stationarity for the
collapsed sampler.

## References

* [T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard, *Prediction of Total Genetic Value Using
  Genome-Wide Dense Marker Maps* (BayesA and BayesB, pp. 1819–1829)][meuwissen2001prediction].
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.BayesABPriors

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.MixedModel
open scoped BigOperators ENNReal NNReal

/-- **The scaled inverse chi-square law.** Scaled inverse chi-square with real degrees of freedom
and variance scale; `gammaMeasure` uses shape and rate. The probability interpretation requires
`ν, s2 > 0`. -/
noncomputable def scaledInverseChiSquare (ν s2 : ℝ) : Measure ℝ :=
  (gammaMeasure (ν / 2) (1 / 2)).map (fun w => ν * s2 / w)

/-- **The scaled inverse chi-square density.** For `v > 0`,
`(ν s2 / 2) ^ (ν / 2) / Γ(ν / 2) * v ^ (-(ν / 2 + 1)) * exp(-ν s2 / (2 v))`, and `0` for
`v ≤ 0`. -/
noncomputable def inverseChiSquareDensity (ν s2 v : ℝ) : ℝ :=
  if 0 < v then
    (ν * s2 / 2) ^ (ν / 2) / Real.Gamma (ν / 2) *
      v ^ (-(ν / 2 + 1)) * Real.exp (-(ν * s2 / (2 * v)))
  else 0

/-- **The scaled Student density.** Density of `√s2 t_ν`, with real positive degrees of freedom
and variance scale. -/
noncomputable def studentDensity (ν s2 t : ℝ) : ℝ :=
  Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi * s2) * Real.Gamma (ν / 2)) *
    (1 + t ^ 2 / (ν * s2)) ^ (-(ν + 1) / 2)

/-- **The Student t law.** The measure with density `studentDensity ν 1` with respect to
Lebesgue measure. -/
noncomputable def studentMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν 1 t))

/-- **The centered isotropic Gaussian on a segment.** The multivariate Gaussian on `ℝ^d` with
mean `0` and covariance `v I`. -/
noncomputable def segmentGaussian (d : ℕ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- **The BayesA/BayesB variance prior.** `π = 0` gives BayesA; `0 ≤ π ≤ 1` gives the BayesB
spike and slab. -/
noncomputable def variancePrior (ν s2 π : ℝ) : Measure ℝ :=
  ENNReal.ofReal π • Measure.dirac 0 +
    ENNReal.ofReal (1 - π) • scaledInverseChiSquare ν s2

/-- **The joint prior of a segment's variance and effects.** Draw the variance `v` from
`variancePrior ν s2 π`, then the effects from `segmentGaussian d v`. -/
noncomputable def segmentPrior (d : ℕ) (ν s2 π : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (variancePrior ν s2 π).bind fun v =>
    (segmentGaussian d v).map (fun g => (v, g))

/-- **The marker-effect prior.** The product over the segments `j` of
`segmentPrior (d j) ν s2 π`. -/
noncomputable def markerPrior (m : ℕ) (d : Fin m → ℕ) (ν s2 π : ℝ) :
    Measure ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) :=
  Measure.pi (fun j => segmentPrior (d j) ν s2 π)

/-- **The residual law.** `n` independent `N(0, σe2)` residuals. -/
noncomputable def residualLaw (n : ℕ) (σe2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 σe2)

/-- **The genomic response.** For marker draws and residuals `z`,
`yᵢ = μ + ∑ⱼ ∑ₖ xᵢⱼₖ gⱼₖ + eᵢ`, where `gⱼ` are the effects of segment `j` and `e` the
residuals. -/
noncomputable def genomicResponse (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ)
    (z : ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  fun i => μ + ∑ j, ∑ k, x i j k * (z.1 j).2 k + z.2 i

/-- **The response law given the markers.** Independent responses
`yᵢ ~ N(μ + ∑ⱼ ∑ₖ xᵢⱼₖ gⱼₖ, σe2)`, where `gⱼ` are the effects of segment `j`. -/
noncomputable def responseGivenMarkers (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ) (σe2 : ℝ≥0)
    (z : (j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => gaussianReal (μ + ∑ j, ∑ k, x i j k * (z j).2 k) σe2)

/-- **The variance conditional.** A specified version of the variance conditional. At the atom,
positive spike weight selects `δ₀`; conditioning on nonzero effects selects the conjugate slab. -/
noncomputable def varianceUpdate (d : ℕ) (ν s2 π : ℝ)
    (g : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  if 0 < π ∧ g = 0 then Measure.dirac 0
  else scaledInverseChiSquare (ν + d) ((ν * s2 + ∑ k, g k ^ 2) / (ν + d))

/-- **Normalization of a measure.** `(P univ)⁻¹ • P`, the probability measure proportional to
`P` when its total mass is finite and positive. -/
noncomputable def normalize {α : Type*} [MeasurableSpace α] (P : Measure α) : Measure α :=
  (P Set.univ)⁻¹ • P

/-- **The segment likelihood.** For a segment update, `b` is the intercept plus contributions of
the other, fixed segments; `X` consists of this segment's genotype codes. -/
noncomputable def likelihood (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0)
    (g : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∏ i, gaussianPDF (b i + ∑ k, X i k * g k) σe2 (y i)

/-- **The segment posterior.** The prior `segmentPrior d ν s2 π` reweighted by the segment
likelihood of its effects, then normalized. -/
noncomputable def segmentPosterior (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentPrior d ν s2 π).withDensity
    (fun z => likelihood d n X b y σe2 z.2))

/-- **The effect conditional.** The Gaussian `segmentGaussian d v` reweighted by the segment
likelihood, then normalized: the effects given the variance `v` and the data. -/
noncomputable def effectUpdate (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  normalize ((segmentGaussian d v).withDensity (likelihood d n X b y σe2))

/-- **The alternating Gibbs variance step.** Draw the effects from `effectUpdate` at the current
variance `v`, then a new variance from `varianceUpdate`. -/
noncomputable def gibbsVarianceStep (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) (v : ℝ) : Measure ℝ :=
  (effectUpdate d n X b y σe2 v).bind (varianceUpdate d ν s2 π)

/-- **The collapsed segment likelihood.** The likelihood with this segment's effects integrated
out. -/
noncomputable def collapsedWeight (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, likelihood d n X b y σe2 g ∂segmentGaussian d v

/-- **The collapsed variance posterior.** The variance prior reweighted by the collapsed segment
likelihood, then normalized. -/
noncomputable def collapsedPosterior (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) : Measure ℝ :=
  normalize ((variancePrior ν s2 π).withDensity (collapsedWeight d n X b y σe2))

/-- **The collapsed Metropolis–Hastings step.** Independence Metropolis–Hastings using the
variance prior as proposal.
The acceptance ratio therefore contains only the collapsed likelihood weights. -/
noncomputable def collapsedMHStep (d n : ℕ) (ν s2 π : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (σe2 : ℝ≥0) (v : ℝ) : Measure ℝ :=
  let q := variancePrior ν s2 π
  let a := fun v' => min 1
    (collapsedWeight d n X b y σe2 v' / collapsedWeight d n X b y σe2 v)
  q.withDensity a + (1 - ∫⁻ v', a v' ∂q) • Measure.dirac v

/-- **The fixed-variance response law of one segment.** The fixed-variance response law, an
instance of the mixed-model prerequisite. -/
theorem map_segment_response (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (v : ℝ) (hv : 0 ≤ v) (σe2 : ℝ≥0) :
    ((segmentGaussian d v).prod (segmentGaussian n σe2)).map
      (fun z => toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) b +
        toEuclideanLin X z.1 + z.2) =
      multivariateGaussian (toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) b)
        (phenCov X (v • 1) ((σe2 : ℝ) • 1)) := by
  let : IsProbabilityMeasure (segmentGaussian d v) := by
    unfold segmentGaussian
    infer_instance
  let : IsProbabilityMeasure (segmentGaussian n σe2) := by
    unfold segmentGaussian
    infer_instance
  exact map_mixedModel_response Prod.fst Prod.snd measurable_fst measurable_snd
    (indepFun_prod measurable_id measurable_id) 1 b X (v • 1) ((σe2 : ℝ) • 1)
    (Matrix.PosSemidef.one.smul hv) (Matrix.PosSemidef.one.smul σe2.coe_nonneg)
    (by simp [Measure.map_fst_prod, segmentGaussian])
    (by simp [Measure.map_snd_prod, segmentGaussian])

end Domains.Biology.StatisticalGenetics.BayesABPriors

end

namespace WantedExt.Biology.BayesABPriorsWanted

section

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt Real Set Filter
open Domains.Biology.StatisticalGenetics.BayesABPriors
open Domains.Biology.StatisticalGenetics.BayesABPriors renaming normalize → normalizeMass
open scoped BigOperators ENNReal NNReal Topology

private lemma slab_prob {ν s2 : ℝ} (hν : 0 < ν) : IsProbabilityMeasure
    (scaledInverseChiSquare ν s2) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun w : ℝ =>
      ν * s2 / w)).aemeasurable).2
    (isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num))

-- The reciprocal change of variables contributes a Jacobian of ν s² / v².
private lemma reciprocal_gamma_density {ν s2 v : ℝ} (hν : 0 < ν) (hs2 : 0 < s2) (hv : 0 < v) :
    (ν * s2 / v ^ 2) * gammaPDFReal (ν / 2) (1 / 2) (ν * s2 / v) =
      inverseChiSquareDensity ν s2 v := by
  let c := ν * s2
  let a := ν / 2
  have hc : 0 < c := mul_pos hν hs2
  change c / v ^ 2 * gammaPDFReal a (1 / 2) (c / v) = _
  rw [gammaPDFReal, ite_eq_left (div_pos hc hv).le, inverseChiSquareDensity, ite_eq_left hv]
  change c / v ^ 2 * ((1 / 2 : ℝ) ^ a / Gamma a * (c / v) ^ (a - 1) * exp (-(1 / 2 * (c / v)))) =
    (c / 2) ^ a / Gamma a * v ^ (-(a + 1)) * exp (-(c / (2 * v)))
  have he : 1 / 2 * (c / v) = c / (2 * v) := by ring
  rw [he, div_rpow hc.le hv.le, div_rpow hc.le (by norm_num), one_div, inv_rpow (by norm_num),
    rpow_sub_one hc.ne', rpow_sub_one hv.ne', rpow_neg hv.le, rpow_add_one hv.ne']
  field_simp

private lemma slab_density {ν s2 : ℝ} (hν : 0 < ν) (hs2 : 0 < s2) :
    scaledInverseChiSquare ν s2 = volume.withDensity (fun v =>
        ENNReal.ofReal (inverseChiSquareDensity ν s2 v)) := by
  let c := ν * s2
  have hc : 0 < c := mul_pos hν hs2
  let f := fun w : ℝ => c / w
  have hf : Measurable f := by fun_prop
  have hi : Function.Involutive f := by intro x; simp [f, hc.ne']
  ext s hs
  rw [scaledInverseChiSquare, Measure.map_apply hf hs, gammaMeasure, withDensity_apply _ (hf hs),
      withDensity_apply _ hs]
  have hpre : f ⁻¹' s =ᵐ[volume] f '' (s \ {0}) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
    change f x ∈ s ↔ ∃ y ∈ s \ {0}, f y = x
    constructor
    · intro h
      exact ⟨f x, ⟨h, div_ne_zero hc.ne' hx⟩, hi x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hi y]; exact hy.1
  have hdiff : s \ {0} =ᵐ[volume] s := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
    simp [hx]
  rw [setLIntegral_congr hpre, lintegral_image_eq_lintegral_abs_deriv_mul (hs.diff
      (measurableSet_singleton 0))
    (f' := fun v => -c / v ^ 2) (fun x hx => by
      simpa [f] using ((hasDerivAt_const x c).fun_div (hasDerivAt_id x) (show x ≠ 0 from
          hx.2)).hasDerivWithinAt)
    hi.injective.injOn, setLIntegral_congr hdiff]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with v hv
  intro _
  rcases lt_or_gt_of_ne hv with hv | hv
  · simp [f, gammaPDF_of_neg (div_neg_of_pos_of_neg hc hv), inverseChiSquareDensity,
      not_lt_of_gt hv]
  · rw [neg_div, abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos hv)), gammaPDF,
      ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (reciprocal_gamma_density hν hs2 hv)

-- In u = 1 + t²/(ν s²), the density ratio is a positive constant times exp(bu)/uᵃ.
private lemma student_tail {ν s2 : ℝ} (hν : 0 < ν) (hs2 : 0 < s2)
    (σ2 : ℝ≥0) (hσ : 0 < σ2) :
    Tendsto (fun t => studentDensity ν s2 t / gaussianPDFReal 0 σ2 t) atTop atTop := by
  have hσ' : 0 < (σ2 : ℝ) := hσ
  let a := (ν + 1) / 2
  let b := ν * s2 / (2 * σ2)
  let u := fun t : ℝ => 1 + t ^ 2 / (ν * s2)
  let C := Real.Gamma a / (Real.sqrt (ν * Real.pi * s2) * Real.Gamma (ν / 2)) *
    Real.sqrt (2 * Real.pi * σ2) * Real.exp (-b)
  have hC : 0 < C := by
    have := Real.Gamma_pos_of_pos (by dsimp [a]; positivity : 0 < a)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < ν / 2)
    dsimp [C]; positivity
  have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_left _ _
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (mul_pos hν hs2))
  have h := (tendsto_exp_mul_div_rpow_atTop a b (by dsimp [b]; positivity)).comp hu
  refine (h.const_mul_atTop hC).congr (fun t => ?_)
  have hut : 0 < u t := by dsimp [u]; positivity
  simp only [Function.comp_apply, C, studentDensity, gaussianPDFReal, sub_zero, neg_div,
    Real.exp_neg]
  have he : b * u t = b + t ^ 2 / (2 * σ2) := by dsimp [b, u]; field_simp
  rw [he, Real.exp_add]
  change _ = Real.Gamma a / _ * ((u t) ^ (-a)) / _
  rw [Real.rpow_neg hut.le]
  field_simp

-- Pair a draw from a kernel with its input.
private lemma bind_pair_eq_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsSFiniteKernel K] :
    μ.bind (fun a => (K a).map (Prod.mk a)) = μ ⊗ₘ K := by
  rw [Measure.compProd_eq_comp_prod]
  change _ = μ.bind (fun a => (Kernel.id ×ₖ K) a)
  congr 1
  funext a
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

private noncomputable def segmentKernel (d : ℕ) : Kernel ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun := segmentGaussian d
  measurable' := by
    change Measurable ((Function.uncurry (multivariateGaussian (ι := Fin d))) ∘
      fun v : ℝ => (0, v • 1))
    apply Measurable.comp (measurable_multivariateGaussian (ι := Fin d))
    exact measurable_const.prodMk (measurable_id.smul measurable_const)

private instance segmentKernel_markov (d : ℕ) : IsMarkovKernel (segmentKernel d) :=
  ⟨fun v => inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ
      (Fin d)) (v • 1)))⟩

private lemma prior_prob {ν s2 p : ℝ} [IsProbabilityMeasure (scaledInverseChiSquare ν s2)]
    (hp : 0 ≤ p) (hp' : p ≤ 1) : IsProbabilityMeasure (variancePrior ν s2 p) where
  measure_univ := by simp [variancePrior, ← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]

private lemma segment_eq (d : ℕ) (ν s2 p : ℝ) [SFinite (variancePrior ν s2 p)] :
    segmentPrior d ν s2 p = variancePrior ν s2 p ⊗ₘ segmentKernel d :=
  bind_pair_eq_compProd (variancePrior ν s2 p) (segmentKernel d)

private lemma segment_prob (d : ℕ) (ν s2 p : ℝ) [IsProbabilityMeasure (variancePrior ν s2 p)] :
    IsProbabilityMeasure (segmentPrior d ν s2 p) := by rw [segment_eq]; infer_instance

private lemma segment_marginals (d : ℕ) (ν s2 p : ℝ) [SFinite (variancePrior ν s2 p)] :
    (segmentPrior d ν s2 p).map Prod.fst = variancePrior ν s2 p ∧
    (segmentPrior d ν s2 p).map Prod.snd = (variancePrior ν s2 p).bind (segmentGaussian d) := by
  rw [segment_eq]
  exact ⟨Measure.fst_compProd _ _, Measure.snd_compProd _ _⟩

private lemma likelihood_meas (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0) : Measurable (likelihood d n X b y σe2) := by
  unfold likelihood gaussianPDF gaussianPDFReal
  fun_prop

private lemma spike_mass {ν s2 p : ℝ}
    (hslab : scaledInverseChiSquare ν s2 = volume.withDensity
      (fun v => ENNReal.ofReal (inverseChiSquareDensity ν s2 v))) :
    variancePrior ν s2 p {0} = ENNReal.ofReal p := by simp [variancePrior, hslab]

private lemma zero_gauss (d : ℕ) : segmentGaussian d 0 = Measure.dirac 0 := by
  simp [segmentGaussian, multivariateGaussian]

private lemma variance_update_meas (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν) :
    Measurable (varianceUpdate d ν s2 p) := by
  let a := ν + d
  let G := gammaMeasure (a / 2) (1 / 2)
  have : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure (by dsimp [a]; positivity)
      (by norm_num)
  let F := fun z : EuclideanSpace ℝ (Fin d) × ℝ => a * ((ν * s2 + ∑ k, z.1 k ^ 2) / a) / z.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hm : Measurable fun g : EuclideanSpace ℝ (Fin d) => G.map (fun w => F (g, w)) := by
    rw [Measure.measurable_measure]
    intro t ht
    convert measurable_measure_prodMk_left (ν := G) (ht.preimage hF) using 1
    ext g
    exact Measure.map_apply (hF.comp measurable_prodMk_left) ht
  exact Measurable.ite ((MeasurableSet.const _).inter
      (measurableSet_singleton 0)) measurable_const hm

-- The isotropic Gaussian factors as a constant times a power of the variance and an exponential.
private lemma isotropic_pdf (d : ℕ) (g : EuclideanSpace ℝ (Fin d)) {v : ℝ} (hv : 0 < v) :
    multivariateGaussianPDFReal 0 (v • 1) g = (√(2 * Real.pi) ^ d)⁻¹ *
      v ^ (-(d : ℝ) / 2) * Real.exp (-(∑ k, g k ^ 2) / (2 * v)) := by
  let := invertibleOfNonzero hv.ne'
  rw [multivariateGaussianPDFReal, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    sub_zero, Matrix.inv_smul _ v (by simp), inv_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, invOf_eq_inv]
  have hsq : (√(v ^ d))⁻¹ = v ^ (-(d : ℝ) / 2) := by
    rw [neg_div, rpow_neg hv.le, sqrt_eq_rpow, ← rpow_natCast_mul hv.le]
    congr 2; ring
  rw [hsq, dotProduct]
  simp only [← sq]
  congr 2
  ring

private noncomputable def gDensity (d : ℕ) (v : ℝ) (g : EuclideanSpace ℝ (Fin d)) :=
  (√(2 * Real.pi) ^ d)⁻¹ * v ^ (-(d : ℝ) / 2) * Real.exp (-(∑ k, g k ^ 2) / (2 * v))

private noncomputable def marginalFactor (d : ℕ) (ν s2 : ℝ) (g : EuclideanSpace ℝ (Fin d)) :=
  (ν * s2 / 2) ^ (ν / 2) / Real.Gamma (ν / 2) * (√(2 * Real.pi) ^ d)⁻¹ *
    Real.Gamma ((ν + d) / 2) / ((ν * s2 + ∑ k, g k ^ 2) / 2) ^ ((ν + d) / 2)

-- Factor the slab joint density in reverse order: effect marginal times variance conditional.
private lemma conjugate_factor (d : ℕ) (ν s2 : ℝ) (g : EuclideanSpace ℝ (Fin d))
    (hν : 0 < ν) (hs2 : 0 < s2) (v : ℝ) :
    inverseChiSquareDensity ν s2 v * gDensity d v g =
      marginalFactor d ν s2 g * inverseChiSquareDensity (ν + d)
        ((ν * s2 + ∑ k, g k ^ 2) / (ν + d)) v := by
  by_cases hv : 0 < v
  · let N := ν * s2 + ∑ k, g k ^ 2
    have ha : 0 < ν + (d : ℝ) := by positivity
    have hN : 0 < N := by dsimp [N]; positivity
    have hc : (ν + d) * (N / (ν + d)) = N := by field_simp
    simp only [inverseChiSquareDensity, hv, ↓reduceIte, gDensity, marginalFactor]
    change _ = _ * (((ν + d) * (N / (ν + d)) / 2) ^ ((ν + d) / 2) / _ * _ * _)
    rw [hc]
    have hpow : v ^ (-(ν / 2 + 1)) * v ^ (-(d : ℝ) / 2) = v ^ (-((ν + d) / 2 + 1)) := by
      rw [← rpow_add hv]; congr 1; ring
    have hexp : exp (-(ν * s2 / (2 * v))) * exp (-(∑ k,
        g k ^ 2) / (2 * v)) = exp (-(N / (2 * v))) := by
      rw [← exp_add]; dsimp [N]; congr 1; ring
    have hΓ : 0 < Gamma ((ν + d) / 2) := Gamma_pos_of_pos (by positivity)
    have hNpow : 0 < (N / 2) ^ ((ν + d) / 2) := rpow_pos_of_pos (by positivity) _
    generalize hZ : (√(2 * Real.pi) ^ d)⁻¹ = Z
    calc _ = ((ν * s2 / 2) ^ (ν / 2) / Gamma (ν / 2) * Z) *
          (v ^ (-(ν / 2 + 1)) * v ^ (-(d : ℝ) / 2)) *
          (exp (-(ν * s2 / (2 * v))) * exp (-(∑ k, g k ^ 2) / (2 * v))) := by ring
      _ = _ := by rw [hpow, hexp]; change _ = _ * _ * _ / ((N / 2) ^ ((ν + d) / 2)) * _; field_simp
  · simp [inverseChiSquareDensity, hv]

-- A joint density is the marginal density times the conditional density wherever the marginal is
-- positive.
private lemma compProd_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ρ : Measure B) [SFinite μ] [SFinite ρ] (K : Kernel A B) [IsSFiniteKernel K]
    (f : A → ℝ≥0∞) (g : A × B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hK : ∀ a, f a ≠ 0 → K a = ρ.withDensity (fun b => g (a, b))) :
    (μ.withDensity f) ⊗ₘ K = (μ.prod ρ).withDensity (fun z => f z.1 * g z) := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  have hfg : Measurable (fun z : A × B => f z.1 * g z) := (hf.comp measurable_fst).mul hg
  rw [Measure.lintegral_compProd hu,
    lintegral_withDensity_eq_lintegral_mul _ hf hu.lintegral_kernel_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ hfg hu, lintegral_prod _ (hfg.mul hu).aemeasurable]
  refine lintegral_congr fun a => ?_
  by_cases ha : f a = 0
  · simp [ha]
  · change f a * (∫⁻ b, u (a, b) ∂K a) = _
    have hga : Measurable (fun b => g (a,b)) := hg.comp measurable_prodMk_left
    have hua : Measurable (fun b => u (a,b)) := hu.comp measurable_prodMk_left
    rw [hK a ha, lintegral_withDensity_eq_lintegral_mul _ hga hua,
      ← lintegral_const_mul _ (hga.mul hua)]
    exact lintegral_congr fun b => (mul_assoc _ _ _).symm

-- Densities factorizing in both orders give the same joint measure after exchanging coordinates.
private lemma swap_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ρ : Measure B) [SFinite μ] [SFinite ρ]
    (f : A × B → ℝ≥0∞) (hf : Measurable f) :
    ((ρ.prod μ).withDensity (fun z => f z.swap)).map Prod.swap = (μ.prod ρ).withDensity f := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  rw [lintegral_map hu measurable_swap, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun z : B × A => f z.swap) from hf.comp measurable_swap)
    (show Measurable (fun z : B × A => u z.swap) from hu.comp measurable_swap),
    lintegral_withDensity_eq_lintegral_mul _ hf hu]
  exact lintegral_prod_swap (fun z => f z * u z)

private lemma reverse_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure B) [SFinite μ] (K : Kernel B A) [IsSFiniteKernel K] :
    μ.bind (fun b => (K b).map (fun a => (a,b))) = (μ ⊗ₘ K).map Prod.swap := by
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ measurable_swap]
  change _ = μ.bind _
  congr 1
  funext b
  rw [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_swap measurable_prodMk_left]
  rfl

private noncomputable def conjugateKernel (d : ℕ) (ν s2 : ℝ) (hν : 0 < ν) :
    Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ⟨varianceUpdate d ν s2 0, variance_update_meas d ν s2 0 hν⟩

private lemma variance_update_prob (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν)
    (g : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (varianceUpdate d ν s2 p g) := by
  unfold varianceUpdate
  split_ifs
  · infer_instance
  · exact slab_prob (by positivity)

private instance conjugate_markov (d : ℕ) (ν s2 : ℝ) (hν : 0 < ν) :
    IsMarkovKernel (conjugateKernel d ν s2 hν) := ⟨variance_update_prob d ν s2 0 hν⟩

private noncomputable def effectsSlab (d : ℕ) (ν s2 : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun g => ENNReal.ofReal (marginalFactor d ν s2 g))

private instance effectsSlab_sfinite (d : ℕ) (ν s2 : ℝ) : SFinite (effectsSlab d ν s2) :=
  inferInstanceAs (SFinite (volume.withDensity _))

-- Tonelli and pointwise factorization identify both disintegrations, prior to adding the spike.
private lemma slab_joint (d : ℕ) (ν s2 : ℝ) (hν : 0 < ν) (hs2 : 0 < s2) :
    scaledInverseChiSquare ν s2 ⊗ₘ segmentKernel d =
      (effectsSlab d ν s2 ⊗ₘ conjugateKernel d ν s2 hν).map Prod.swap := by
  let D := fun v => ENNReal.ofReal (inverseChiSquareDensity ν s2 v)
  let G := fun z : ℝ × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (gDensity d z.1 z.2)
  let M := fun g => ENNReal.ofReal (marginalFactor d ν s2 g)
  let H := fun z : EuclideanSpace ℝ (Fin d) × ℝ => ENNReal.ofReal
    (inverseChiSquareDensity (ν + d) ((ν * s2 + ∑ k, z.1 k ^ 2) / (ν + d)) z.2)
  have hD : Measurable D := by
    dsimp [D, inverseChiSquareDensity]
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hG : Measurable G := by dsimp [G, gDensity]; fun_prop
  have hM : Measurable M := by dsimp [M, marginalFactor]; fun_prop
  have hH : Measurable H := by
    dsimp [H, inverseChiSquareDensity]
    apply Measurable.ennreal_ofReal
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (by fun_prop) measurable_const
  have hGD : ∀ v, D v ≠ 0 → segmentKernel d v = volume.withDensity (fun g => G (v,g)) := by
    intro v hv
    have hpos : 0 < v := by contrapose! hv; simp [D, inverseChiSquareDensity, not_lt.mpr hv]
    change multivariateGaussian 0 (v • 1) = _
    rw [multivariateGaussian_eq_withDensity _ (Matrix.PosDef.one.smul hpos)]
    congr 1; funext g; exact congrArg ENNReal.ofReal (isotropic_pdf d g hpos)
  have hHD : ∀ g, M g ≠ 0 → conjugateKernel d ν s2 hν g = volume.withDensity (fun v => H (g,v)) :=
      by
    intro g _
    change varianceUpdate d ν s2 0 g = _
    simp only [varianceUpdate, lt_irrefl, false_and, ↓reduceIte]
    exact slab_density (by positivity) (by positivity)
  rw [slab_density hν hs2, compProd_density volume volume (segmentKernel d) D G hD hG hGD,
    effectsSlab, compProd_density volume volume (conjugateKernel d ν s2 hν) M H hM hH hHD]
  have hfac (z : EuclideanSpace ℝ (Fin d) × ℝ) : M z.1 * H z = D z.2 * G z.swap := by
    have hM0 : 0 ≤ marginalFactor d ν s2 z.1 := by
      unfold marginalFactor
      have := Gamma_pos_of_pos (by positivity : 0 < ν / 2)
      have := Gamma_pos_of_pos (by positivity : 0 < (ν + d) / 2)
      positivity
    have hD0 : 0 ≤ inverseChiSquareDensity ν s2 z.2 := by
      unfold inverseChiSquareDensity
      have := Gamma_pos_of_pos (by positivity : 0 < ν / 2)
      split_ifs <;> positivity
    dsimp [M,H,D,G]
    rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul hD0, conjugate_factor d ν s2 z.1 hν hs2]
  simp_rw [hfac]
  exact (swap_density volume volume (fun z => D z.1 * G z) ((hD.comp measurable_fst).mul hG)).symm

private noncomputable def reverseKernel (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν) :
    Kernel (EuclideanSpace ℝ (Fin d)) ℝ :=
  ⟨varianceUpdate d ν s2 p, variance_update_meas d ν s2 p hν⟩

private instance reverse_markov (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν) :
    IsMarkovKernel (reverseKernel d ν s2 p hν) := ⟨variance_update_prob d ν s2 p hν⟩

private lemma dirac_pair {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] (K : Kernel A B) [IsSFiniteKernel K] (a : A) (b : B)
    (h : K a = Measure.dirac b) : Measure.dirac a ⊗ₘ K = Measure.dirac (a,b) := by
  ext s hs
  rw [Measure.dirac_compProd_apply hs, h, Measure.dirac_apply' _ (measurable_prodMk_left hs),
      Measure.dirac_apply' _ hs]
  rfl

private lemma snd_swap_joint {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsMarkovKernel K] :
    ((μ ⊗ₘ K).map Prod.swap).map Prod.snd = μ := by
  rw [Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd _ _

private lemma segment_split (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : segmentPrior d ν s2 p =
    ENNReal.ofReal p • Measure.dirac (0,0) + ENNReal.ofReal (1-p) •
      (scaledInverseChiSquare ν s2 ⊗ₘ segmentKernel d) := by
  have := slab_prob (s2 := s2) hν
  have := prior_prob (ν := ν) (s2 := s2) hp hp'
  rw [segment_eq, variancePrior, Measure.compProd_add_left, Measure.compProd_smul_left,
    Measure.compProd_smul_left, dirac_pair _ _ _ (zero_gauss d)]

private lemma effects_marginal (d : ℕ) (ν s2 p : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : (segmentPrior d ν s2 p).map Prod.snd =
    ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1-p) • effectsSlab d ν s2 := by
  rw [segment_split d ν s2 p hν hp hp', Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_snd, slab_joint d ν s2 hν hs2, snd_swap_joint]

-- The conditional on a nonzero effect agrees with the slab; a positive atom uses δ₀ instead.
private lemma prior_reverse (d : ℕ) (hd : 0 < d) (ν s2 p : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : segmentPrior d ν s2 p =
    (((segmentPrior d ν s2 p).map Prod.snd) ⊗ₘ reverseKernel d ν s2 p hν).map Prod.swap := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have : NullSingletonClass (effectsSlab d ν s2) :=
      inferInstanceAs (NullSingletonClass (volume.withDensity _))
  have hsl : effectsSlab d ν s2 ⊗ₘ reverseKernel d ν s2 p hν =
      effectsSlab d ν s2 ⊗ₘ conjugateKernel d ν s2 hν := by
    apply Measure.compProd_congr
    filter_upwards [Measure.ae_ne (effectsSlab d ν s2) 0] with g hg
    change varianceUpdate d ν s2 p g = varianceUpdate d ν s2 0 g
    simp [varianceUpdate, hg]
  rw [effects_marginal d ν s2 p hν hs2 hp hp', segment_split d ν s2 p hν hp hp',
      Measure.compProd_add_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left, hsl,
        Measure.map_add _ _ measurable_swap,
    Measure.map_smul _ measurable_swap.aemeasurable,
        Measure.map_smul _ measurable_swap.aemeasurable,
    ← slab_joint d ν s2 hν hs2]
  congr 1
  rcases eq_or_lt_of_le hp with rfl | hp₀
  · simp
  · have h0 : reverseKernel d ν s2 p hν 0 = Measure.dirac 0 := by
      change varianceUpdate d ν s2 p 0 = _
      simp [varianceUpdate, hp₀]
    rw [dirac_pair _ _ _ h0, Measure.map_dirac' measurable_swap]
    rfl

private lemma shift_law (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ) (σe2 : ℝ≥0)
    (z : (j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) :
    (residualLaw n σe2).map (fun e => genomicResponse m n d μ x (z,e)) =
      responseGivenMarkers m n d μ x σe2 z := by
  let b := fun i => μ + ∑ j, ∑ k, x i j k * (z j).2 k
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 σe2)).map (fun e i => b i + e i) =
      Measure.pi (fun i => gaussianReal (b i) σe2)
  refine (measurePreserving_pi _ _ (fun i => ?_)).map_eq
  refine ⟨measurable_const_add _, ?_⟩
  simpa using gaussianReal_map_const_add (μ := 0) (v := σe2) (b i)

private lemma response_law (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ) (σe2 : ℝ≥0)
    (M : Measure ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j)))) :
    Measurable (genomicResponse m n d μ x) ∧
    (M.prod (residualLaw n σe2)).map (fun z => (z.1, genomicResponse m n d μ x z)) =
      M.bind (fun z => (responseGivenMarkers m n d μ x σe2 z).map (fun y => (z, y))) := by
  have hm : Measurable (genomicResponse m n d μ x) := by unfold genomicResponse; fun_prop
  refine ⟨hm, ?_⟩
  have : IsProbabilityMeasure (residualLaw n σe2) :=
      inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
      (measurable_fst.prodMk hm).aemeasurable]
  congr 1
  funext z
  rw [← shift_law, Measure.map_map (measurable_fst.prodMk hm) measurable_prodMk_left,
    Measure.map_map (show Measurable (fun y : Fin n → ℝ => (z,y)) from measurable_prodMk_left)
      (show Measurable (fun e => genomicResponse m n d μ x (z,e)) from
          hm.comp measurable_prodMk_left)]
  rfl

private lemma spike_events (d : ℕ) (hd : 0 < d) (ν s2 p : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (segmentPrior d ν s2 p) {z | z.2 = 0} = ENNReal.ofReal p ∧
    (∀ᵐ z ∂segmentPrior d ν s2 p, z.1 = 0 ↔ z.2 = 0) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hM := effects_marginal d ν s2 p hν hs2 hp hp'
  have hc := slab_density hν hs2
  have hμ : IsProbabilityMeasure (scaledInverseChiSquare ν s2) := slab_prob hν
  constructor
  · change (segmentPrior d ν s2 p) (Prod.snd ⁻¹' {0}) = _
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton _), hM]
    simp [effectsSlab]
  · rw [segment_split d ν s2 p hν hp hp', ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure ?_ _⟩
    let J := scaledInverseChiSquare ν s2 ⊗ₘ segmentKernel d
    have hfst : J.map Prod.fst = scaledInverseChiSquare ν s2 := Measure.fst_compProd _ _
    have hsnd : J.map Prod.snd = effectsSlab d ν s2 := by
      dsimp [J]; rw [slab_joint d ν s2 hν hs2, snd_swap_joint]
    have h₁ : ∀ᵐ z ∂J, z.1 ≠ 0 := by
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton (0 : ℝ)).compl).mp
      rw [hfst, hc]; exact Measure.ae_ne _ _
    have h₂ : ∀ᵐ z ∂J, z.2 ≠ 0 := by
      apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton (0 : EuclideanSpace ℝ
          (Fin d))).compl).mp
      rw [hsnd, effectsSlab]; exact Measure.ae_ne _ _
    filter_upwards [h₁, h₂] with z hz hz' using by simp [hz,hz']

-- Reweighting on a statistic commutes with taking its law.
private lemma map_density_stat {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (F : A → B) (hF : Measurable F) (L : B → ℝ≥0∞) (hL : Measurable L) :
    (μ.withDensity (fun x => L (F x))).map F = (μ.map F).withDensity L := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  have hc : Measurable fun x => L (F x) := hL.comp hF
  have hd : Measurable fun x => u (F x) := hu.comp hF
  rw [lintegral_map hu hF, lintegral_withDensity_eq_lintegral_mul _ hc hd,
    lintegral_withDensity_eq_lintegral_mul _ hL hu, lintegral_map (hL.mul hu) hF]
  rfl

private lemma scalar_factor (ν s2 : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (g : EuclideanSpace ℝ (Fin 1)) : marginalFactor 1 ν s2 g = studentDensity ν s2 (g 0) := by
  let c := ν * s2
  let a := ν / 2
  let b := (ν + 1) / 2
  let L := 1 + (g 0) ^ 2 / c
  have hc : 0 < c := mul_pos hν hs2
  have hL : 0 < L := by dsimp [L]; positivity
  have hN : (c + (g 0) ^ 2) / 2 = c / 2 * L := by dsimp [L]; field_simp
  have hpow : (c / 2) ^ b = (c / 2) ^ a * √(c / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add (by positivity)]; congr 1; dsimp [a,b]; ring
  have hsqrt : √(c / 2) * √(2 * Real.pi) = √(ν * Real.pi * s2) := by
    rw [← sqrt_mul (by positivity : 0 ≤ c / 2)]; congr 1; dsimp [c]; ring
  simp only [marginalFactor, Nat.cast_one, Fin.sum_univ_one, pow_one, studentDensity]
  change (c / 2) ^ a / Gamma a * (√(2 * Real.pi))⁻¹ * Gamma b / ((c + (g 0) ^ 2) / 2) ^ b =
    Gamma b / (√(ν * Real.pi * s2) * Gamma a) * L ^ (-(ν + 1) / 2)
  rw [hN, mul_rpow (by positivity : 0 ≤ c / 2) hL.le, hpow, ← hsqrt, neg_div, rpow_neg hL.le]
  have hpa : 0 < (c / 2) ^ a := rpow_pos_of_pos (by positivity) _
  field_simp
  rfl

private lemma student_scale (ν s2 : ℝ) (hν : 0 < ν) (hs2 : 0 < s2) :
    (studentMeasure ν).map (fun t => √s2 * t) = volume.withDensity (fun t =>
        ENNReal.ofReal (studentDensity ν s2 t)) := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  have hD (s : ℝ) : Measurable (fun t => ENNReal.ofReal (studentDensity ν s t)) := by
    dsimp [studentDensity]; fun_prop
  have hsc : Measurable (fun t : ℝ => √s2 * t) := by fun_prop
  have hsqr : 0 < √s2 := sqrt_pos.mpr hs2
  have hfac (t : ℝ) : √s2 * studentDensity ν s2 (√s2 * t) = studentDensity ν 1 t := by
    rw [studentDensity, studentDensity, mul_one, mul_one,
        sqrt_mul (by positivity : 0 ≤ ν * Real.pi), mul_pow, sq_sqrt hs2.le,
      show s2 * t^2 / (ν*s2) = t^2/ν by field_simp]
    field_simp
  rw [lintegral_map hu hsc, studentMeasure, lintegral_withDensity_eq_lintegral_mul _ (hD 1)
    (show Measurable (fun t => u (√s2 * t)) from hu.comp hsc),
        lintegral_withDensity_eq_lintegral_mul _ (hD s2) hu]
  conv_rhs => rw [lintegral_comp_mul_left_of_pos hsqr]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hsqr.le, hfac]

private lemma coordinate_gauss {d : ℕ} (k : Fin d) (v : ℝ) (hv : 0 ≤ v) :
    (segmentGaussian d v).map (fun g => g k) = gaussianReal 0 v.toNNReal := by
  simpa [segmentGaussian] using (measurePreserving_eval_multivariateGaussian (μ :=
      (0 : EuclideanSpace ℝ (Fin d)))
    (Matrix.PosSemidef.one.smul hv) (i := k)).map_eq

-- An isotropic Gaussian coordinate has the same law at every dimension. Reduce to one coordinate.
private lemma coordinate_law (d : ℕ) (k : Fin d) (ν s2 : ℝ) (hν : 0 < ν) (hs2 : 0 < s2) :
    (segmentPrior d ν s2 0).map (fun z => z.2 k) =
    volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν s2 t)) := by
  let Q := scaledInverseChiSquare ν s2
  have : IsProbabilityMeasure Q := slab_prob hν
  have hQ : ∀ᵐ v ∂Q, 0 ≤ v := by
    rw [show Q = _ from slab_density hν hs2, ae_withDensity_iff]
    · refine ae_of_all _ fun v hv => ?_
      contrapose! hv
      simp [inverseChiSquareDensity, not_lt_of_gt hv]
    · apply Measurable.ennreal_ofReal
      exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  let S := fun n => (segmentPrior n ν s2 0).map Prod.snd
  have hnum (n : ℕ) (j : Fin n) : (S n).map (fun g => g j) = Q.bind (fun v =>
      gaussianReal 0 v.toNNReal) := by
    have : IsProbabilityMeasure (variancePrior ν s2 0) := by
      simpa [variancePrior] using ‹IsProbabilityMeasure Q›
    have hm : Measurable (segmentGaussian n) := (segmentKernel n).measurable
    rw [show S n = Q.bind (segmentGaussian n) by
        simpa [S,Q,variancePrior] using (segment_marginals n ν s2 0).2,
      Measure.map_bind hm.aemeasurable (by fun_prop)]
    apply Measure.bind_congr_right
    filter_upwards [hQ] with v hv using coordinate_gauss j v hv
  have hvol : MeasurePreserving (fun g : EuclideanSpace ℝ (Fin 1) => g 0) :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp (PiLp.volume_preserving_ofLp (ι :=
        Fin 1))
  have hm : Measurable (fun t => ENNReal.ofReal (studentDensity ν s2 t)) := by
    dsimp [studentDensity]; fun_prop
  change (segmentPrior d ν s2 0).map ((fun g : EuclideanSpace ℝ (Fin d) => g k) ∘ Prod.snd) = _
  rw [← Measure.map_map (by fun_prop) measurable_snd]
  change (S d).map _ = _
  rw [hnum d k, ← hnum 1 0, show S 1 = effectsSlab 1 ν s2 by
      simpa [S] using effects_marginal 1 ν s2 0 hν hs2 le_rfl zero_le_one,
    effectsSlab]
  simp_rw [scalar_factor ν s2 hν hs2]
  rw [map_density_stat _ _ hvol.measurable _ hm, hvol.map_eq]

-- An independence sampler with acceptance ratio given by a strictly positive finite weight.
private noncomputable def acceptWeight {A : Type*} (w : A → ℝ≥0∞) (a b : A) := min 1 (w b / w a)

private noncomputable def acceptMove {A : Type*} [MeasurableSpace A] (q : Measure A)
    (w : A → ℝ≥0∞) (a : A) :=
  q.withDensity (acceptWeight w a) + (1 - ∫⁻ b, acceptWeight w a b ∂q) • Measure.dirac a

private lemma accept_meas {A : Type*} [MeasurableSpace A] {w : A → ℝ≥0∞} (hw : Measurable w) :
    Measurable (Function.uncurry (acceptWeight w)) := by
  unfold acceptWeight Function.uncurry
  fun_prop

private lemma move_meas {A : Type*} [MeasurableSpace A] (q : Measure A) [IsProbabilityMeasure q]
    {w : A → ℝ≥0∞} (hw : Measurable w) : Measurable (acceptMove q w) := by
  rw [Measure.measurable_measure]
  intro s hs
  have h := accept_meas hw
  have h₁ : Measurable (fun a => ∫⁻ b in s, acceptWeight w a b ∂q) := h.lintegral_prod_right'
  have h₂ : Measurable (fun a => ∫⁻ b, acceptWeight w a b ∂q) := h.lintegral_prod_right'
  simp only [acceptMove, add_apply, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  exact h₁.add ((measurable_const.sub h₂).mul
      ((Measure.measurable_coe hs).comp Measure.measurable_dirac))

private lemma accepted_mass_le {A : Type*} [MeasurableSpace A] (q : Measure A)
    [IsProbabilityMeasure q]
    (w : A → ℝ≥0∞) (a : A) : ∫⁻ b, acceptWeight w a b ∂q ≤ 1 :=
  (lintegral_mono (fun _ => min_le_left _ _)).trans (by simp)

private lemma move_prob {A : Type*} [MeasurableSpace A] (q : Measure A) [IsProbabilityMeasure q]
    (w : A → ℝ≥0∞) (a : A) : IsProbabilityMeasure (acceptMove q w a) where
  measure_univ := by simp [acceptMove, withDensity_apply,
      add_tsub_cancel_of_le (accepted_mass_le q w a)]

private lemma move_pos {A : Type*} [MeasurableSpace A] (q : Measure A) {w : A → ℝ≥0∞}
    (hw : Measurable w) (hw₀ : ∀ a, 0 < w a ∧ w a < ⊤) (a : A)
    {s : Set A} (hs : MeasurableSet s) (hqs : 0 < q s) : 0 < acceptMove q w a s := by
  have ha (v) : 0 < acceptWeight w a v :=
    lt_min zero_lt_one (ENNReal.div_pos (hw₀ v).1.ne' (hw₀ a).2.ne)
  have hm : Measurable (acceptWeight w a) := measurable_const.min (hw.div_const _)
  have hacc : 0 < q.withDensity (acceptWeight w a) s := by
    rw [withDensity_apply _ hs, setLIntegral_pos_iff hm,
      show Function.support (acceptWeight w a) = univ from eq_univ_of_forall fun v => (ha v).ne',
      univ_inter]
    exact hqs
  change 0 < q.withDensity (acceptWeight w a) s + _
  exact hacc.trans_le (le_self_add)

private lemma balanced_flow {A : Type*} {w : A → ℝ≥0∞} (hw : ∀ a, 0 < w a ∧ w a < ⊤)
    (a b : A) : w a * acceptWeight w a b = w b * acceptWeight w b a := by
  have he (a b : A) : w a * acceptWeight w a b = min (w a) (w b) := by
    rw [acceptWeight, mul_min, mul_one, mul_comm (w a),
        ENNReal.div_mul_cancel (hw a).1.ne' (hw a).2.ne]
  rw [he, he, min_comm]

-- Swap the accepted flow by detailed balance; the remaining mass stays at its starting point.
private lemma invariant_move {A : Type*} [MeasurableSpace A] (q : Measure A)
    [IsProbabilityMeasure q]
    {w : A → ℝ≥0∞} (hw : Measurable w) (hpos : ∀ a, 0 < w a ∧ w a < ⊤) :
    (q.withDensity w).bind (acceptMove q w) = q.withDensity w := by
  ext s hs
  let A₀ := acceptWeight w
  have hm : Measurable (Function.uncurry A₀) := accept_meas hw
  have ha : Measurable (fun a => ∫⁻ b in s, A₀ a b ∂q) := hm.lintegral_prod_right'
  have ht : Measurable (fun a => ∫⁻ b, A₀ a b ∂q) := hm.lintegral_prod_right'
  have hsym : ∫⁻ a, w a * (∫⁻ b in s, A₀ a b ∂q) ∂q = ∫⁻ b in s, w b * (∫⁻ a, A₀ b a ∂q) ∂q := by
    calc _ = ∫⁻ a, ∫⁻ b in s, w a * A₀ a b ∂q ∂q := by
            refine lintegral_congr fun a => ?_
            rw [lintegral_const_mul' _ _ (hpos a).2.ne]
      _ = ∫⁻ b in s, ∫⁻ a, w a * A₀ a b ∂q ∂q :=
          lintegral_lintegral_swap ((hw.comp measurable_fst).mul hm).aemeasurable
      _ = _ := by
            refine lintegral_congr fun b => ?_
            simp_rw [show ∀ a, w a * A₀ a b = w b * A₀ b a from fun a => balanced_flow hpos a b]
            rw [lintegral_const_mul' _ _ (hpos b).2.ne]
  have hKs : Measurable fun a => acceptMove q w a s :=
      (Measure.measurable_coe hs).comp (move_meas q hw)
  rw [Measure.bind_apply hs (move_meas q hw).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hw hKs, withDensity_apply _ hs]
  have h (a : A) : w a * acceptMove q w a s = w a * (∫⁻ b in s, A₀ a b ∂q) +
      s.indicator (fun a => w a * (1 - ∫⁻ b, A₀ a b ∂q)) a := by
    by_cases hmem : a ∈ s <;> simp [acceptMove, withDensity_apply _ hs, Measure.dirac_apply' _ hs,
        Set.indicator, hmem, mul_add, A₀]
  change ∫⁻ a, w a * acceptMove q w a s ∂q = _
  simp_rw [h]
  have hsA : Measurable (fun a => w a * ∫⁻ b in s, A₀ a b ∂q) := hw.mul ha
  have htA : Measurable (fun a => w a * ∫⁻ b, A₀ a b ∂q) := hw.mul ht
  rw [lintegral_add_left hsA, lintegral_indicator hs, hsym, ← lintegral_add_left htA]
  exact lintegral_congr fun a => by rw [← mul_add, add_tsub_cancel_of_le (accepted_mass_le q w a),
      mul_one]

private lemma positive_lintegral {B : Type*} [MeasurableSpace B] (μ : Measure B)
    [IsProbabilityMeasure μ]
    {L : B → ℝ≥0∞} (hL : Measurable L) (hpos : ∀ b, 0 < L b) : 0 < ∫⁻ b, L b ∂μ := by
  rw [lintegral_pos_iff_support hL, show Function.support L =
      univ from Set.eq_univ_of_forall fun b => (hpos b).ne']
  simp

private lemma posterior_norm {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (h0 : μ univ ≠ 0) (hT : μ univ ≠ ⊤) : IsProbabilityMeasure (normalizeMass μ) where
  measure_univ := by simp [normalizeMass, ENNReal.inv_mul_cancel h0 hT]

private lemma normalize_map_measure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (f : A → B) (hf : Measurable f) :
    (normalizeMass μ).map f =
      normalizeMass (μ.map f) := by
  simp [normalizeMass, Measure.map_apply hf, Measure.map_smul _ hf.aemeasurable]

private lemma normalize_joint_measure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (K : Kernel A B) [IsMarkovKernel K] :
    normalizeMass (μ ⊗ₘ K) =
    normalizeMass μ ⊗ₘ K := by
  simp [normalizeMass, Measure.compProd_smul_left]

private lemma gaussian_lik_bounds (d n : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (b y : EuclideanSpace ℝ (Fin n)) (s : ℝ≥0) (hs : 0 < s) (g : EuclideanSpace ℝ (Fin d)) :
    0 < likelihood d n X b y s g ∧ likelihood d n X b y s g ≤ (ENNReal.ofReal (Real.sqrt
        (2 * Real.pi * s))⁻¹) ^ n := by
  unfold likelihood
  constructor
  · exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos _ _ _ hs.ne')).ne')
  · calc _ ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.sqrt (2 * Real.pi * s))⁻¹ :=
      Finset.prod_le_prod fun i _ => by
              apply ENNReal.ofReal_le_ofReal
              rw [gaussianPDFReal]
              exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
                  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
         _ = _ := by simp

private lemma weighted_kernel_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (K : Kernel A B) [IsSFiniteKernel K] (L : B → ℝ≥0∞) (hL : Measurable L) :
    Measurable (fun a => normalizeMass ((K a).withDensity L)) := by
  rw [Measure.measurable_measure]
  intro s hs
  simp only [normalizeMass, smul_apply, smul_eq_mul,
    withDensity_apply _ hs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hL.lintegral_kernel (κ := K)).inv.mul (hL.setLIntegral_kernel hs)

-- Each likelihood normalizer passes from the effect conditional to the variance marginal.
private lemma weighted_joint {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (q : Measure A) [SFinite q] (K E : Kernel A B) [IsMarkovKernel K] [IsMarkovKernel E]
    (L : B → ℝ≥0∞) (hL : Measurable L) (w : A → ℝ≥0∞) (hw : Measurable w)
    (hw₀ : ∀ a, 0 < w a ∧ w a < ⊤) (hE : ∀ a, E a = (w a)⁻¹ • (K a).withDensity L) :
    (q ⊗ₘ K).withDensity (fun z => L z.2) = (q.withDensity w) ⊗ₘ E := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  have hL' : Measurable (fun z : A × B => L z.2) := hL.comp measurable_snd
  rw [lintegral_withDensity_eq_lintegral_mul _ hL' hu,
    Measure.lintegral_compProd (hL'.mul hu), Measure.lintegral_compProd hu,
    lintegral_withDensity_eq_lintegral_mul _ hw hu.lintegral_kernel_prod_right']
  refine lintegral_congr fun a => ?_
  change _ = w a * ∫⁻ b, u (a,b) ∂E a
  rw [hE, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hw₀ a).1.ne' (hw₀ a).2.ne, one_mul,
    lintegral_withDensity_eq_lintegral_mul _ hL (show Measurable (fun b =>
        u (a,b)) from hu.comp measurable_prodMk_left)]
  rfl

private lemma posterior_identities (d n : ℕ) (hd : 0 < d) (ν s2 p : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (X : Matrix (Fin n) (Fin d) ℝ) (b y : EuclideanSpace ℝ (Fin n))
    (s : ℝ≥0) (hs : 0 < s) :
    let P := segmentPosterior d n ν s2 p X b y s
    let C := collapsedPosterior d n ν s2 p X b y s
    IsProbabilityMeasure P ∧ IsProbabilityMeasure C ∧
    (∀ v, 0 < collapsedWeight d n X b y s v ∧ collapsedWeight d n X b y s v < ⊤) ∧
    Measurable (effectUpdate d n X b y s) ∧
        (∀ v, IsProbabilityMeasure (effectUpdate d n X b y s v)) ∧
    P.map Prod.fst = C ∧ P = (P.map Prod.snd).bind (fun g =>
        (varianceUpdate d ν s2 p g).map (fun v => (v,g))) ∧
    effectUpdate d n X b y s 0 = Measure.dirac 0 ∧
    (0 < p → gibbsVarianceStep d n ν s2 p X b y s 0 = Measure.dirac 0) ∧
    Measurable (collapsedMHStep d n ν s2 p X b y s) ∧
        (∀ v, IsProbabilityMeasure (collapsedMHStep d n ν s2 p X b y s v)) ∧
    C.bind (collapsedMHStep d n ν s2 p X b y s) = C ∧
    (p < 1 → 0 < collapsedMHStep d n ν s2 p X b y s 0 {v | v ≠ 0}) ∧
    (C.bind (collapsedMHStep d n ν s2 p X b y s)).bind (fun v =>
        (effectUpdate d n X b y s v).map (fun g => (v,g))) = P := by
  intro P C
  let q := variancePrior ν s2 p
  let K := segmentKernel d
  let L := likelihood d n X b y s
  let w := collapsedWeight d n X b y s
  let J := segmentPrior d ν s2 p
  let R := reverseKernel d ν s2 p hν
  have hL : Measurable L := likelihood_meas ..
  have hw : Measurable w := hL.lintegral_kernel (κ := K)
  let B := (ENNReal.ofReal (Real.sqrt (2 * Real.pi * s))⁻¹) ^ n
  have hB : B < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hL₀ (g) := (gaussian_lik_bounds d n X b y s hs g).1
  have hwb (v) : w v ≤ B := calc
    _ ≤ ∫⁻ _g, B ∂K v := lintegral_mono fun g => (gaussian_lik_bounds d n X b y s hs g).2
    _ = B := by simp
  have hw₀ (v) : 0 < w v ∧ w v < ⊤ := ⟨positive_lintegral (K v) hL hL₀, (hwb v).trans_lt hB⟩
  have hms : Measurable (effectUpdate d n X b y s) := weighted_kernel_meas K L hL
  let E : Kernel ℝ (EuclideanSpace ℝ (Fin d)) := ⟨effectUpdate d n X b y s, hms⟩
  have hmass (v) : (K v).withDensity L univ = w v := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; rfl
  have hE (v) : E v = (w v)⁻¹ • (K v).withDensity L := by
    change ((K v).withDensity L univ)⁻¹ • (K v).withDensity L = _
    rw [hmass]
  have : IsMarkovKernel E := ⟨fun v =>
      posterior_norm (hmass v ▸ (hw₀ v).1.ne') (hmass v ▸ (hw₀ v).2.ne)⟩
  have := slab_prob (s2 := s2) hν
  have hq : IsProbabilityMeasure q := prior_prob hp hp'
  have hC : IsProbabilityMeasure C := by
    apply posterior_norm
    · simpa [withDensity_apply] using (positive_lintegral q hw (fun v => (hw₀ v).1)).ne'
    · have h : (∫⁻ v, w v ∂q) ≤ B := (lintegral_mono hwb).trans (by simp)
      simpa [withDensity_apply] using (h.trans_lt hB).ne
  have hJ : J = q ⊗ₘ K := segment_eq d ν s2 p
  have hfwd : P = C ⊗ₘ E := by
    change normalizeMass (J.withDensity (fun z => L z.2)) = _
    rw [hJ, weighted_joint q K E L hL w hw hw₀ hE, normalize_joint_measure]
    rfl
  have hP : IsProbabilityMeasure P := hfwd ▸ inferInstance
  have hback : P = ((P.map Prod.snd) ⊗ₘ R).map Prod.swap := by
    let ρ := J.map Prod.snd
    have hJprob : IsProbabilityMeasure J := hJ ▸ inferInstance
    have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
        measurable_snd.aemeasurable).2 inferInstance
    have hr : J = (ρ ⊗ₘ R).map Prod.swap := prior_reverse d hd ν s2 p hν hs2 hp hp'
    have hr' : J.withDensity (fun z => L z.2) = ((ρ.withDensity L) ⊗ₘ R).map Prod.swap := by
      rw [Measure.withDensity_compProd hL, hr]
      exact (map_density_stat (ρ ⊗ₘ R) Prod.swap measurable_swap (fun z =>
          L z.2) (hL.comp measurable_snd)).symm
    have h' : P = ((normalizeMass (ρ.withDensity L)) ⊗ₘ R).map Prod.swap := by
      change normalizeMass (J.withDensity _) = _
      rw [hr', ← normalize_map_measure _ _ measurable_swap, normalize_joint_measure]
    have : SFinite (normalizeMass (ρ.withDensity L)) :=
      inferInstanceAs (SFinite (_ • ρ.withDensity L))
    simp only [h', snd_swap_joint]
  have hzero : E 0 = Measure.dirac 0 := by
    rw [hE]
    have hK0 : K 0 = Measure.dirac 0 := zero_gauss d
    have hw0 : w 0 = L 0 := by change ∫⁻ g, L g ∂K 0 = L 0; simp [hK0]
    rw [hK0, dirac_withDensity, smul_smul, ← hw0,
        ENNReal.inv_mul_cancel (hw₀ 0).1.ne' (hw₀ 0).2.ne, one_smul]
  have hmh : Measurable (collapsedMHStep d n ν s2 p X b y s) := move_meas q hw
  have hinv : C.bind (collapsedMHStep d n ν s2 p X b y s) = C := by
    change ((_ : ℝ≥0∞) • q.withDensity w).bind (acceptMove q w) = _ • q.withDensity w
    rw [Measure.bind_smul _ _ (move_meas q hw).aemeasurable, invariant_move q hw hw₀]
  have hsnd : IsProbabilityMeasure (P.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  refine ⟨hP, hC, hw₀, hms, fun v => inferInstanceAs (IsProbabilityMeasure (E v)),
    hfwd ▸ Measure.fst_compProd C E, hback.trans (reverse_bind (P.map Prod.snd) R).symm, hzero, ?_,
    hmh, move_prob q w, hinv, ?_, ?_⟩
  · intro hp₀
    change (E 0).bind _ = _
    rw [hzero, Measure.dirac_bind (variance_update_meas d ν s2 p hν)]
    simp [varianceUpdate, hp₀]
  · intro hp₁
    let S : Set ℝ := {0}ᶜ
    have hS : MeasurableSet S := (measurableSet_singleton _).compl
    have hqS : 0 < q S := by
      rw [show q S = 1 - ENNReal.ofReal p by
          rw [prob_compl_eq_one_sub (measurableSet_singleton _), spike_mass (slab_density hν hs2)]]
      exact tsub_pos_of_lt (by simpa using
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).2 hp₁)
    exact move_pos q hw hw₀ 0 hS hqS
  · rw [hinv, hfwd]
    exact bind_pair_eq_compProd C E

end

public section

open MeasureTheory ProbabilityTheory Matrix MetaMathlibExt
open Domains.Biology.StatisticalGenetics.BayesABPriors
open scoped BigOperators ENNReal NNReal

/-- **Distributional identities of the BayesA and BayesB priors.** There are finitely many nonempty
segments, real degrees of freedom `ν > 0`, variance scale `s2 > 0`, and `π ∈ [0,1]`.
BayesA is the `π = 0` instance of the independently generated segment hierarchy.
Each coordinate marginal, including a scalar segment, is `√s2 t_ν`,
with the ratio of its density to every centered normal density `N(0, σ2)`,
`σ2 > 0`, tending to infinity as the effect tends to positive infinity;
its variance conditional has degrees of freedom `ν+d` and scale
`(ν s2 + gᵀg)/(ν+d)`. Disintegration identities specify conditional versions.

BayesB has zero variance and zero effects on the same event almost surely, of
probability `π`. For positive residual variance, the same variance conditional
remains valid given data and the effects. Its specified alternating Gibbs step
is trapped at zero when `π > 0`. The displayed collapsed independence
Metropolis–Hastings step preserves the variance posterior and can leave zero
when `π < 1`; drawing effects afterward reconstructs the joint posterior.
Other segments are held fixed during this single-segment data update.
This states distributional identities, not a quantitative shrinkage comparison.

Source: T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard,
"Prediction of total genetic value using genome-wide dense marker maps",
Genetics 157 (2001), 1819–1829, https://doi.org/10.1093/genetics/157.4.1819. -/
theorem bayesA_bayesB_marker_priors (m : ℕ) (hm : 0 < m) (d : Fin m → ℕ)
    (hd : ∀ j, 0 < d j) (ν s2 π : ℝ) (hν : 0 < ν) (hs2 : 0 < s2)
    (hπ₀ : 0 ≤ π) (hπ₁ : π ≤ 1) :
    IsProbabilityMeasure (scaledInverseChiSquare ν s2) ∧
    scaledInverseChiSquare ν s2 =
      volume.withDensity (fun v => ENNReal.ofReal (inverseChiSquareDensity ν s2 v)) ∧
    IsProbabilityMeasure (studentMeasure ν) ∧
    (∀ σ2 : ℝ≥0, 0 < σ2 →
      Filter.Tendsto (fun t => studentDensity ν s2 t / gaussianPDFReal 0 σ2 t)
        Filter.atTop Filter.atTop) ∧
    (∀ p : ℝ, p = 0 ∨ p = π →
      IsProbabilityMeasure (markerPrior m d ν s2 p) ∧
      iIndepFun (fun j z => z j) (markerPrior m d ν s2 p) ∧
      (∀ j, (markerPrior m d ν s2 p).map (fun z => z j) = segmentPrior (d j) ν s2 p) ∧
      (∀ j,
        IsProbabilityMeasure (segmentPrior (d j) ν s2 p) ∧
        (segmentPrior (d j) ν s2 p).map Prod.fst = variancePrior ν s2 p ∧
        (segmentPrior (d j) ν s2 p).map Prod.snd =
          (variancePrior ν s2 p).bind (segmentGaussian (d j)) ∧
        Measurable (varianceUpdate (d j) ν s2 p) ∧
        (∀ g, IsProbabilityMeasure (varianceUpdate (d j) ν s2 p g)) ∧
        segmentPrior (d j) ν s2 p =
          ((segmentPrior (d j) ν s2 p).map Prod.snd).bind
            (fun g => (varianceUpdate (d j) ν s2 p g).map (fun v => (v, g)))) ∧
      (∀ n : ℕ, ∀ σe2 : ℝ≥0,
        IndepFun Prod.fst Prod.snd ((markerPrior m d ν s2 p).prod (residualLaw n σe2)) ∧
        iIndepFun (fun i e => e i) (residualLaw n σe2) ∧
        (∀ i, (residualLaw n σe2).map (fun e => e i) = gaussianReal 0 σe2) ∧
        ∀ (μ : ℝ) (x : (i : Fin n) → (j : Fin m) → Fin (d j) → ℝ),
          Measurable (genomicResponse m n d μ x) ∧
          ((markerPrior m d ν s2 p).prod (residualLaw n σe2)).map
            (fun z => (z.1, genomicResponse m n d μ x z)) =
              (markerPrior m d ν s2 p).bind (fun z =>
                (responseGivenMarkers m n d μ x σe2 z).map (fun y => (z, y))))) ∧
    (∀ j (k : Fin (d j)),
      (segmentPrior (d j) ν s2 0).map (fun z => z.2 k) =
        (studentMeasure ν).map (fun t => Real.sqrt s2 * t) ∧
      (segmentPrior (d j) ν s2 0).map (fun z => z.2 k) =
        volume.withDensity (fun t => ENNReal.ofReal (studentDensity ν s2 t))) ∧
    (variancePrior ν s2 π) {0} = ENNReal.ofReal π ∧
    (∀ j,
      (segmentPrior (d j) ν s2 π) {z | z.2 = 0} = ENNReal.ofReal π ∧
      (∀ᵐ z ∂segmentPrior (d j) ν s2 π, z.1 = 0 ↔ z.2 = 0)) ∧
    (∀ j (n : ℕ), (hn : 0 < n) → ∀ (X : Matrix (Fin n) (Fin (d j)) ℝ)
        (b y : EuclideanSpace ℝ (Fin n)) (σe2 : ℝ≥0), 0 < σe2 →
      let P := segmentPosterior (d j) n ν s2 π X b y σe2
      let C := collapsedPosterior (d j) n ν s2 π X b y σe2
      IsProbabilityMeasure P ∧ IsProbabilityMeasure C ∧
      (∀ v, 0 < collapsedWeight (d j) n X b y σe2 v ∧
        collapsedWeight (d j) n X b y σe2 v < ⊤) ∧
      Measurable (effectUpdate (d j) n X b y σe2) ∧
      (∀ v, IsProbabilityMeasure (effectUpdate (d j) n X b y σe2 v)) ∧
      P.map Prod.fst = C ∧
      P = (P.map Prod.snd).bind
        (fun g => (varianceUpdate (d j) ν s2 π g).map (fun v => (v, g))) ∧
      effectUpdate (d j) n X b y σe2 0 = Measure.dirac 0 ∧
      (0 < π → gibbsVarianceStep (d j) n ν s2 π X b y σe2 0 = Measure.dirac 0) ∧
      Measurable (collapsedMHStep (d j) n ν s2 π X b y σe2) ∧
      (∀ v, IsProbabilityMeasure (collapsedMHStep (d j) n ν s2 π X b y σe2 v)) ∧
      C.bind (collapsedMHStep (d j) n ν s2 π X b y σe2) = C ∧
      (π < 1 → 0 < collapsedMHStep (d j) n ν s2 π X b y σe2 0 {v | v ≠ 0}) ∧
      (C.bind (collapsedMHStep (d j) n ν s2 π X b y σe2)).bind
        (fun v => (effectUpdate (d j) n X b y σe2 v).map (fun g => (v, g))) = P) := by
  have hslab := slab_prob (s2 := s2) hν
  let j₀ : Fin m := ⟨0, hm⟩
  let k₀ : Fin (d j₀) := ⟨0, hd j₀⟩
  have hstudent : IsProbabilityMeasure (studentMeasure ν) := by
    have := slab_prob (s2 := 1) hν
    have := prior_prob (ν := ν) (s2 := 1) (p := 0) le_rfl zero_le_one
    have hprob := segment_prob (d j₀) ν 1 0
    rw [studentMeasure, ← coordinate_law (d j₀) k₀ ν 1 hν zero_lt_one]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob
  refine ⟨hslab, slab_density hν hs2, hstudent, student_tail hν hs2, ?_, ?_,
    spike_mass (slab_density hν hs2), fun j => spike_events (d j) (hd j) ν s2 π hν hs2 hπ₀ hπ₁, ?_⟩
  · intro p hp
    obtain ⟨hp₀, hp₁⟩ : 0 ≤ p ∧ p ≤ 1 := by
      rcases hp with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hπ₀, hπ₁⟩
    have := prior_prob (ν := ν) (s2 := s2) hp₀ hp₁
    have hseg (j : Fin m) : IsProbabilityMeasure (segmentPrior (d j) ν s2 p) := segment_prob ..
    have hmark : IsProbabilityMeasure (markerPrior m d ν s2 p) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
    refine ⟨hmark, iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id),
      fun j => (measurePreserving_eval _ j).map_eq, ?_, ?_⟩
    · intro j
      have hmarg := segment_marginals (d j) ν s2 p
      have : IsProbabilityMeasure ((segmentPrior (d j) ν s2 p).map Prod.snd) :=
        (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 (hseg j)
      exact ⟨hseg j, hmarg.1, hmarg.2, variance_update_meas (d j) ν s2 p hν,
        variance_update_prob (d j) ν s2 p hν,
            (prior_reverse (d j) (hd j) ν s2 p hν hs2 hp₀ hp₁).trans
          (reverse_bind _ (reverseKernel (d j) ν s2 p hν)).symm⟩
    · intro n σe2
      have : IsProbabilityMeasure (residualLaw n σe2) :=
          inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
      exact ⟨indepFun_prod measurable_id measurable_id,
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id),
        fun i => (measurePreserving_eval _ i).map_eq,
        fun μ x => response_law m n d μ x σe2 (markerPrior m d ν s2 p)⟩
  · intro j k
    have h := coordinate_law (d j) k ν s2 hν hs2
    exact ⟨h.trans (student_scale ν s2 hν hs2).symm, h⟩
  · intro j n _ X b y σe2 hσ
    exact posterior_identities (d j) n (hd j) ν s2 π hν hs2 hπ₀ hπ₁ X b y σe2 hσ

end

end WantedExt.Biology.BayesABPriorsWanted
