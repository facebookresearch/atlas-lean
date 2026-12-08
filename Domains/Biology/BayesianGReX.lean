/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.InverseGamma
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.CondDistrib
import MathlibExt.MeasureTheory.Measure.PiWithDensity

/-!
# Bayesian genetically regulated expression with cis- and trans-eQTL priors

The BGW-TWAS Bayesian variable-selection expression model and its posterior-mean
identification of genetically regulated expression (GReX). This file declares the per-SNP-class
hyperparameters (`Hyperparameters`), the latent inclusion indicator (`inclusion`), SNP effects
in the latent representation (`effects`), the linear expression predictor (`linearPredictor`),
the latent prior given hyperparameters (`latentPrior`), the per-class spike-and-slab law
(`spikeSlab`), the sampling law (`samplingLaw`), the Gaussian log-likelihood (`logLikelihood`),
the likelihood-defined posterior (`posterior`), the posterior inclusion probability
(`posteriorInclusionProbability`), the posterior slab mean conditional on inclusion
(`posteriorSlabMean`), and Bayesian GReX (`grex`).

It proves `grex_eq_posteriorMean`: conditional on the shared hyperparameters, the SNP effects
are independent spike-and-slab; the sampling law has the Gaussian product density; the
posterior is a probability measure; each posterior effect mean factors as the posterior
inclusion probability (which lies in `[0, 1]`) times the conditional slab mean; and GReX with
exact posterior weights is the posterior mean of the test-cohort linear predictor.

Source (the model and the GReX sum: Material and Methods, Equations 1–5; the posterior-mean
identification above is not stated there): J. M. Luningham, J. Chen, S. Tang, et al.,
"Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through
Summary Statistics", American Journal of Human Genetics 107 (2020), 714–726,
https://doi.org/10.1016/j.ajhg.2020.08.022.
-/

@[expose] public section

namespace WantedExt.Biology.BayesianGReXWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Hyperparameters per SNP class: an inclusion probability in `[0, 1]` and a nonnegative relative
slab variance for each class, where `true` denotes cis and `false` trans. -/
abbrev Hyperparameters := (Bool → unitInterval) × (Bool → ℝ≥0)

/-- The real-valued latent inclusion indicator: `1` when included, `0` otherwise. -/
def inclusion (γ : Bool) : ℝ := if γ then 1 else 0

/-- SNP effects in the latent representation `wᵢ = γᵢ βᵢ`, with `γᵢ ∈ {0, 1}` the inclusion
indicator and `βᵢ` the slab. -/
def effects {p : ℕ} (γ : Fin p → Bool) (β : Fin p → ℝ) (i : Fin p) : ℝ :=
  inclusion (γ i) * β i

/-- The linear expression predictor of sample `j`, `(X w)ⱼ = ∑ᵢ Xⱼᵢ wᵢ`, for genotypes `X` and
effects `w`. -/
def linearPredictor {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (j : Fin n) : ℝ := ∑ i, X j i * w i

/-- The latent prior given hyperparameters `θ`: independent indicators, SNP `i` included with the
inclusion probability of its class, and independent slabs, slab `i` distributed as
`N(0, σ_c² σε2)` with `σ_c²` the relative slab variance of its class. -/
noncomputable def latentPrior {p : ℕ} (isCis : Fin p → Bool) (σε2 : ℝ≥0)
    (θ : Hyperparameters) : Measure ((Fin p → Bool) × (Fin p → ℝ)) :=
  (Measure.pi fun i => bernoulliMeasure true false (θ.1 (isCis i))).prod
    (Measure.pi fun i => gaussianReal 0 (θ.2 (isCis i) * σε2))

/-- The spike-and-slab law of SNP class `c`: `π_c N(0, σ_c² σε2) + (1 − π_c) δ₀`, where `π_c`
and `σ_c²` are the class's inclusion probability and relative slab variance in `θ`. -/
noncomputable def spikeSlab (θ : Hyperparameters) (c : Bool) (σε2 : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal (θ.1 c : ℝ) • gaussianReal 0 (θ.2 c * σε2) +
    ENNReal.ofReal (1 - (θ.1 c : ℝ)) • Measure.dirac 0

/-- The BVSR sampling law: the law of `X w + ε` with `ε` iid `N(0, σε2)`. -/
noncomputable def samplingLaw {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ)
    (σε2 : ℝ≥0) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 σε2).map
    (fun ε j => linearPredictor X w j + ε j)

/-- The Gaussian log-likelihood of the expression `E`: `∑ⱼ log` of the `N((X w)ⱼ, σε2)` density at
`Eⱼ`, with `w = γ β`. -/
noncomputable def logLikelihood {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (E : Fin n → ℝ) (σε2 : ℝ≥0) (γ : Fin p → Bool) (β : Fin p → ℝ) : ℝ :=
  ∑ j, Real.log (gaussianPDFReal (linearPredictor X (effects γ β) j) σε2 (E j))

/-- The posterior: the prior `P` reweighted by the Gaussian likelihood of `E` given genotypes `X`
and normalized. -/
noncomputable def posterior {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (P : Measure Ω) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) (σε2 : ℝ≥0)
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) : Measure Ω :=
  P.tilted (fun ω => logLikelihood X E σε2 (γ ω) (β ω))

/-- The integral against `ν` of the 0/1 inclusion indicator of SNP `i`; when `ν` is the posterior,
this is the posterior inclusion probability of SNP `i`. -/
noncomputable def posteriorInclusionProbability {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (i : Fin p) : ℝ :=
  ∫ ω, inclusion (γ ω i) ∂ν

/-- Posterior mean of the slab effect conditional on inclusion; zero on a null event. -/
noncomputable def posteriorSlabMean {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (ν : Measure Ω) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) (i : Fin p) : ℝ :=
  ∫ ω, β ω i ∂ProbabilityTheory.cond ν {ω | γ ω i = true}

/-- Bayesian GReX of test sample `j`, `∑ᵢ X̃ⱼᵢ PP̂ᵢ ŵᵢ`: the sum over SNPs `i` of the test genotype
`Xtest j i` times the estimated inclusion probability `PPHat i` times the estimated
conditional slab mean `wHat i`. -/
def grex {m p : ℕ} (Xtest : Fin m → Fin p → ℝ) (PPHat : Fin p → unitInterval)
    (wHat : Fin p → ℝ) (j : Fin m) : ℝ := ∑ i, Xtest j i * (PPHat i : ℝ) * wHat i

private theorem measurable_inclusion : Measurable inclusion :=
  measurable_of_countable _

private theorem measurable_effectsMap {p : ℕ} :
    Measurable fun g : (Fin p → Bool) × (Fin p → ℝ) => fun i => effects g.1 g.2 i := by
  refine measurable_pi_iff.mpr fun i => ?_
  have h1 : Measurable (fun g : (Fin p → Bool) × (Fin p → ℝ) => inclusion (g.1 i)) :=
    measurable_inclusion.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable (fun g : (Fin p → Bool) × (Fin p → ℝ) => g.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  simp only [effects]
  exact h1.mul h2

private theorem measurableSet_inclusion {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (γ : Ω → Fin p → Bool) (hγ : Measurable γ) (i : Fin p) :
    MeasurableSet {ω | γ ω i = true} := by
  exact ((measurable_pi_apply i).comp hγ) (measurableSet_singleton true)

private theorem measurable_logLikelihood {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) (σε2 : ℝ≥0)
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hγ : Measurable γ) (hβ : Measurable β) :
    Measurable fun ω => logLikelihood X E σε2 (γ ω) (β ω) := by
  have heff : ∀ i, Measurable fun ω => effects (γ ω) (β ω) i := fun i => by
    have h1 : Measurable fun ω => inclusion (γ ω i) :=
      measurable_inclusion.comp ((measurable_pi_apply i).comp hγ)
    have h2 : Measurable fun ω => β ω i := (measurable_pi_apply i).comp hβ
    simp only [effects]
    exact h1.mul h2
  have hLP : ∀ j, Measurable fun ω => linearPredictor X (effects (γ ω) (β ω)) j := by
    intro j
    simp only [linearPredictor]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (heff i).const_mul (X j i)
  simp only [logLikelihood]
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Real.measurable_log.comp ?_
  have hglue : Measurable fun ω =>
      (linearPredictor X (effects (γ ω) (β ω)) j, σε2, E j) :=
    (hLP j).prodMk (measurable_const.prodMk measurable_const)
  exact measurable_uncurry_gaussianPDFReal.comp hglue

private theorem prod_pi_mem {p : ℕ} {α β : Fin p → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {mβ : ∀ i, MeasurableSpace (β i)}
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (t : ∀ i, Set (α i × β i)) (ht : ∀ i, MeasurableSet (t i)) :
    ((Measure.pi μ).prod (Measure.pi ν))
        {q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ t i}
      = ∏ i, (μ i).prod (ν i) (t i) := by
  have hT : MeasurableSet {q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ t i} := by
    have hset : {q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ t i}
        = ⋂ i, (fun q : (∀ i, α i) × (∀ i, β i) => (q.1 i, q.2 i)) ⁻¹' (t i) := by
      ext q
      simp
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)) (ht i)
  rw [Measure.prod_apply hT]
  have hinner : ∀ a : ∀ i, α i,
      (Measure.pi ν)
          (Prod.mk a ⁻¹' {q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ t i})
        = ∏ i, ν i {b | (a i, b) ∈ t i} := by
    intro a
    have hset : Prod.mk a ⁻¹' {q : (∀ i, α i) × (∀ i, β i) | ∀ i, (q.1 i, q.2 i) ∈ t i}
        = Set.pi Set.univ (fun i => {b : β i | (a i, b) ∈ t i}) := by
      ext b
      simp
    rw [hset, Measure.pi_pi]
  simp_rw [hinner]
  have hFub : ∫⁻ a, ∏ i, ν i {b | (a i, b) ∈ t i} ∂(Measure.pi μ)
      = ∏ i, ∫⁻ a_i, ν i {b | (a_i, b) ∈ t i} ∂(μ i) :=
    lintegral_fintype_prod_eq_prod (fun i => measurable_measure_prodMk_left (ht i))
  rw [hFub]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.prod_apply (ht i)]
  rfl

private theorem measurable_inclusionMul :
    Measurable (fun q : Bool × ℝ => inclusion q.1 * q.2) := by
  exact (measurable_inclusion.comp measurable_fst).mul measurable_snd

private theorem map_spikeSlabCoord (π : unitInterval) (σ2 : ℝ≥0) :
    ((bernoulliMeasure true false π).prod (gaussianReal 0 σ2)).map
        (fun q : Bool × ℝ => inclusion q.1 * q.2)
      = ENNReal.ofReal (π : ℝ) • gaussianReal 0 σ2
        + ENNReal.ofReal (1 - (π : ℝ)) • Measure.dirac 0 := by
  have hF := measurable_inclusionMul
  have hTrue : (fun q : Bool × ℝ => inclusion q.1 * q.2) ∘ Prod.mk true = id := by
    ext b
    change inclusion true * b = b
    simp [inclusion]
  have hFalse : (fun q : Bool × ℝ => inclusion q.1 * q.2) ∘ Prod.mk false = fun _ => 0 := by
    ext b
    change inclusion false * b = 0
    simp [inclusion]
  have hGuniv : gaussianReal 0 σ2 Set.univ = 1 := by simp
  have hπ : ENNReal.ofReal (π : ℝ) = ((unitInterval.toNNReal π : ℝ≥0) : ℝ≥0∞) := by
    rw [← unitInterval.coe_toNNReal π, ENNReal.ofReal_coe_nnreal]
  have hσ : ENNReal.ofReal (1 - (π : ℝ))
      = ((unitInterval.toNNReal (unitInterval.symm π) : ℝ≥0) : ℝ≥0∞) := by
    rw [← unitInterval.coe_symm_eq, ← unitInterval.coe_toNNReal (unitInterval.symm π),
      ENNReal.ofReal_coe_nnreal]
  rw [bernoulliMeasure_def, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable,
    Measure.map_smul _ hF.aemeasurable, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_map hF measurable_prodMk_left, Measure.map_map hF measurable_prodMk_left,
    hTrue, Measure.map_id, hFalse, Measure.map_const, hGuniv, one_smul, hπ, hσ,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]

private theorem map_latentPrior {p : ℕ} (isCis : Fin p → Bool) (σε2 : ℝ≥0)
    (θ : Hyperparameters) :
    (latentPrior isCis σε2 θ).map
        (fun g : (Fin p → Bool) × (Fin p → ℝ) => fun i => effects g.1 g.2 i)
      = Measure.pi (fun i => spikeSlab θ (isCis i) σε2) := by
  have hprob : ∀ i, IsProbabilityMeasure (spikeSlab θ (isCis i) σε2) := by
    intro i
    have h := map_spikeSlabCoord (θ.1 (isCis i)) (θ.2 (isCis i) * σε2)
    unfold spikeSlab
    rw [← h]
    infer_instance
  have hF : Measurable (fun g : (Fin p → Bool) × (Fin p → ℝ) => fun i => effects g.1 g.2 i) :=
    measurable_effectsMap
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
  have hpre : (fun g : (Fin p → Bool) × (Fin p → ℝ) => fun i => effects g.1 g.2 i) ⁻¹'
        (Set.pi Set.univ s)
      = {q : (Fin p → Bool) × (Fin p → ℝ) | ∀ i,
          (q.1 i, q.2 i) ∈ (fun r : Bool × ℝ => inclusion r.1 * r.2) ⁻¹' (s i)} := by
    ext q
    simp [effects]
  rw [hpre]
  unfold latentPrior
  rw [prod_pi_mem _ _ _ (fun i => measurable_inclusionMul (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold spikeSlab
  rw [← Measure.map_apply measurable_inclusionMul (hs i)]
  exact congrArg (fun m => m (s i))
    (map_spikeSlabCoord (θ.1 (isCis i)) (θ.2 (isCis i) * σε2))

private theorem isProbabilityMeasure_posterior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ) (σε2 : ℝ≥0)
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hγ : Measurable γ) (hβ : Measurable β) (hNoise : 0 < σε2) :
    IsProbabilityMeasure (posterior P X E σε2 γ β) := by
  have hσε : (0 : ℝ) < σε2 := NNReal.coe_pos.mpr hNoise
  have h2π : (0 : ℝ) < 2 * Real.pi * (σε2 : ℝ) := by positivity
  have hle : ∀ (μ x : ℝ),
      gaussianPDFReal μ σε2 x ≤ (√(2 * Real.pi * (σε2 : ℝ)))⁻¹ := by
    intro μ x
    have hnn : (0 : ℝ) ≤ (√(2 * Real.pi * (σε2 : ℝ)))⁻¹ := by positivity
    have hexp1 : Real.exp (-(x - μ) ^ 2 / (2 * (σε2 : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    unfold gaussianPDFReal
    exact mul_le_of_le_one_right hnn hexp1
  have hexp : ∀ ω, Real.exp (logLikelihood X E σε2 (γ ω) (β ω))
      = ∏ j, gaussianPDFReal (linearPredictor X (effects (γ ω) (β ω)) j) σε2 (E j) := by
    intro ω
    unfold logLikelihood
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ =>
      Real.exp_log (gaussianPDFReal_pos _ _ _ hNoise.ne')
  have hmeas : AEStronglyMeasurable
      (fun ω => Real.exp (logLikelihood X E σε2 (γ ω) (β ω))) P :=
    (Real.measurable_exp.comp
      (measurable_logLikelihood X E σε2 γ β hγ hβ)).aestronglyMeasurable
  have hint : Integrable (fun ω => Real.exp (logLikelihood X E σε2 (γ ω) (β ω))) P :=
    Integrable.of_bound hmeas (∏ j, (√(2 * Real.pi * (σε2 : ℝ)))⁻¹) (by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, hexp]
      exact Finset.prod_le_prod₀ (fun j _ => gaussianPDFReal_nonneg _ _ _)
        (fun j _ => hle _ _))
  unfold posterior
  exact isProbabilityMeasure_tilted hint

private theorem effects_eq_indicator {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ) (i : Fin p) :
    ∀ ω, effects (γ ω) (β ω) i
      = {ω | γ ω i = true}.indicator (fun ω => β ω i) ω := by
  intro ω
  by_cases h : γ ω i = true
  · rw [Set.indicator_of_mem h]
    simp [effects, inclusion, h]
  · rw [Set.indicator_of_notMem h]
    simp [effects, inclusion, h]

private theorem posteriorMean_factor {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p : ℕ}
    (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hγ : Measurable γ) (i : Fin p) :
    0 ≤ posteriorInclusionProbability ν γ i ∧
      posteriorInclusionProbability ν γ i ≤ 1 ∧
      (∫ ω, effects (γ ω) (β ω) i ∂ν) =
        posteriorInclusionProbability ν γ i * posteriorSlabMean ν γ β i := by
  have hs : MeasurableSet {ω | γ ω i = true} := measurableSet_inclusion γ hγ i
  have hincl : Measurable fun ω => inclusion (γ ω i) :=
    measurable_inclusion.comp ((measurable_pi_apply i).comp hγ)
  have hInd1 : ∀ ω, inclusion (γ ω i) = {ω | γ ω i = true}.indicator 1 ω := by
    intro ω
    by_cases h : γ ω i = true
    · rw [Set.indicator_of_mem h]
      simp [inclusion, h]
    · rw [Set.indicator_of_notMem h]
      simp [inclusion, h]
  have hIndβ := effects_eq_indicator γ β i
  have hPIP : posteriorInclusionProbability ν γ i = ν.real {ω | γ ω i = true} := by
    unfold posteriorInclusionProbability
    simp_rw [hInd1]
    exact integral_indicator_one hs
  have hIncl1 : Integrable (fun ω => inclusion (γ ω i)) ν :=
    Integrable.of_bound hincl.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      unfold inclusion
      split <;> simp)
  have h1 : (∫ _, (1 : ℝ) ∂ν) = 1 := by simp
  have hge : 0 ≤ posteriorInclusionProbability ν γ i := by
    unfold posteriorInclusionProbability
    exact integral_nonneg (fun ω => by unfold inclusion; split <;> simp)
  have hle : posteriorInclusionProbability ν γ i ≤ 1 := by
    unfold posteriorInclusionProbability
    rw [← h1]
    exact integral_mono hIncl1 (integrable_const 1)
      (fun ω => by unfold inclusion; split <;> simp)
  have hSlab : posteriorSlabMean ν γ β i
      = (ν {ω | γ ω i = true})⁻¹.toReal * ∫ ω in {ω | γ ω i = true}, β ω i ∂ν := by
    unfold posteriorSlabMean ProbabilityTheory.cond
    rw [integral_smul_measure, smul_eq_mul]
  have hfactor : (∫ ω, effects (γ ω) (β ω) i ∂ν) =
      posteriorInclusionProbability ν γ i * posteriorSlabMean ν γ β i := by
    simp_rw [hIndβ, integral_indicator hs, hSlab, hPIP]
    by_cases hr : ν.real {ω | γ ω i = true} = 0
    · have hnull : ν {ω | γ ω i = true} = 0 := (measureReal_eq_zero_iff).mp hr
      have hae : ∀ᵐ ω ∂ν, ω ∉ {ω | γ ω i = true} := by
        rw [ae_iff]
        have heq : {ω | ¬ ω ∉ {ω | γ ω i = true}}
            = {ω | γ ω i = true}ᶜᶜ := rfl
        rw [heq, compl_compl]
        exact hnull
      have hI0 : (∫ ω in {ω | γ ω i = true}, β ω i ∂ν) = 0 := by
        rw [← integral_indicator hs]
        exact integral_eq_zero_of_ae (by
          filter_upwards [hae] with ω hω
          exact Set.indicator_of_notMem hω _)
      rw [hr, hI0, zero_mul]
    · rw [ENNReal.toReal_inv, ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  exact ⟨hge, hle, hfactor⟩

private theorem grex_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p m : ℕ}
    (Xtest : Fin m → Fin p → ℝ) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hγ : Measurable γ)
    (hMean : ∀ i, Integrable (fun ω => β ω i) (ν.restrict {ω | γ ω i = true}))
    (PPHat : Fin p → unitInterval) (wHat : Fin p → ℝ)
    (hExact : ∀ i, (PPHat i : ℝ) = posteriorInclusionProbability ν γ i ∧
      wHat i = posteriorSlabMean ν γ β i) :
    ∀ j, grex Xtest PPHat wHat j =
      ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) j ∂ν := by
  have hfact : ∀ i, (∫ ω, effects (γ ω) (β ω) i ∂ν) =
      posteriorInclusionProbability ν γ i * posteriorSlabMean ν γ β i :=
    fun i => (posteriorMean_factor ν γ β hγ i).2.2
  have hInt : ∀ j i, Integrable (fun ω => Xtest j i * effects (γ ω) (β ω) i) ν := by
    intro j i
    have hs : MeasurableSet {ω | γ ω i = true} := measurableSet_inclusion γ hγ i
    have hind : Integrable ({ω | γ ω i = true}.indicator (fun ω => β ω i)) ν :=
      (integrable_indicator_iff hs).mpr (hMean i)
    have heff : Integrable (fun ω => effects (γ ω) (β ω) i) ν :=
      hind.congr (ae_of_all _ fun ω => (effects_eq_indicator γ β i ω).symm)
    exact heff.const_mul (Xtest j i)
  intro j
  unfold grex linearPredictor
  rw [integral_finsetSum _ (fun i _ => hInt j i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hfact i, (hExact i).1, (hExact i).2, mul_assoc]

set_option linter.unusedVariables false in
/-- In the BGW-TWAS Bayesian variable-selection expression model, SNPs on the target gene's
chromosome within one million base pairs are cis; all others are trans. Reference genotypes
and the observed, covariate-adjusted expression are centered. The sampling model is
`E = Xcis wcis + Xtrans wtrans + ε` with iid `N(0, σε2)` residuals. Conditional on the shared
hyperparameters, independent latent indicators and Gaussian slabs induce independent
spike-and-slab effects, with separate cis/trans inclusion probabilities and slab variances.
The inclusion hyperpriors are `Beta(a c, b c)` and the variance hyperpriors are
`IG(k c, s c)`, where `true` is cis and `false` is trans. The parameters of these proper
hyperpriors and the residual variance are positive.

For the likelihood-defined posterior given `E, X`, the posterior mean of each effect is its
posterior inclusion probability times its conditional slab mean. Consequently, GReX with
exact posterior weights is the posterior mean of the test-cohort linear predictor, averaging
over eQTL inclusion uncertainty. Estimated weights define GReX by the same finite sum; the
posterior-mean identification is asserted when those estimates equal the exact quantities.
The finite first moments required for the stated posterior means are explicit; no moment
condition is imposed on slabs when excluded, or on the prior. Centering is a condition on
observed inputs, not a restriction on every outcome of the Gaussian sampling law. TWAS uses
this imputed expression in an association test with the phenotype.

Source (the model and the GReX sum: Material and Methods, Equations 1–5; the posterior-mean
identification above is not stated there): J. M. Luningham, J. Chen, S. Tang, et al.,
"Bayesian Genome-wide TWAS Method to Leverage both cis- and trans-eQTL Information through
Summary Statistics", American Journal of Human Genetics 107 (2020), 714–726,
https://doi.org/10.1016/j.ajhg.2020.08.022. -/
public theorem grex_eq_posteriorMean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p m : ℕ) (X : Fin n → Fin p → ℝ) (E : Fin n → ℝ)
    (Xtest : Fin m → Fin p → ℝ) (isCis : Fin p → Bool)
    (chromosome : Fin p → ℕ) (geneChromosome : ℕ) (distanceToGene : Fin p → ℕ)
    (hPartition : ∀ i, isCis i = true ↔
      chromosome i = geneChromosome ∧ distanceToGene i ≤ 1000000)
    (hCenteredX : ∀ i, ∑ j, X j i = 0) (hCenteredE : ∑ j, E j = 0)
    (σε2 : ℝ≥0) (hNoise : 0 < σε2)
    (a b k s : Bool → ℝ) (hHyper : ∀ c, 0 < a c ∧ 0 < b c ∧ 0 < k c ∧ 0 < s c)
    (H : Ω → Hyperparameters) (γ : Ω → Fin p → Bool) (β : Ω → Fin p → ℝ)
    (hH : Measurable H) (hγ : Measurable γ) (hβ : Measurable β)
    (hBeta : ∀ c, P.map (fun ω => (H ω).1 c : Ω → ℝ) = betaMeasure (a c) (b c))
    (hIG : ∀ c, P.map (fun ω => (H ω).2 c : Ω → ℝ) = invGammaMeasure (k c) (s c))
    (hLatent : ∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => (γ ω, β ω)) H P θ = latentPrior isCis σε2 θ)
    (hMean : ∀ i, Integrable (fun ω => β ω i)
      ((posterior P X E σε2 γ β).restrict {ω | γ ω i = true}))
    (PPHat : Fin p → unitInterval) (wHat : Fin p → ℝ) :
    (∀ᵐ θ ∂P.map H,
      condDistrib (fun ω => effects (γ ω) (β ω)) H P θ =
        Measure.pi (fun i => spikeSlab θ (isCis i) σε2)) ∧
    (∀ w : Fin p → ℝ, samplingLaw X w σε2 =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun y => ∏ j, gaussianPDF (linearPredictor X w j) σε2 (y j))) ∧
    IsProbabilityMeasure (posterior P X E σε2 γ β) ∧
    (∀ i, 0 ≤ posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ≤ 1 ∧
      (∫ ω, effects (γ ω) (β ω) i ∂posterior P X E σε2 γ β) =
        posteriorInclusionProbability (posterior P X E σε2 γ β) γ i *
          posteriorSlabMean (posterior P X E σε2 γ β) γ β i) ∧
    ((∀ i, (PPHat i : ℝ) = posteriorInclusionProbability (posterior P X E σε2 γ β) γ i ∧
      wHat i = posteriorSlabMean (posterior P X E σε2 γ β) γ β i) →
      ∀ j, grex Xtest PPHat wHat j =
        ∫ ω, linearPredictor Xtest (effects (γ ω) (β ω)) j ∂posterior P X E σε2 γ β) := by
  have hPost : IsProbabilityMeasure (posterior P X E σε2 γ β) :=
    isProbabilityMeasure_posterior P X E σε2 γ β hγ hβ hNoise
  refine ⟨?_, ?_, hPost, ?_, ?_⟩
  · have hY : AEMeasurable (fun ω => (γ ω, β ω)) P := (hγ.prodMk hβ).aemeasurable
    have hcomp := condDistrib_comp hH.aemeasurable hY measurable_effectsMap
    filter_upwards [hLatent, hcomp] with θ hθ1 hθ2
    rw [Kernel.map_apply _ measurable_effectsMap _] at hθ2
    rw [hθ1, map_latentPrior] at hθ2
    exact hθ2
  · intro w
    unfold samplingLaw
    have hmap : ∀ j : Fin n, AEMeasurable (fun ε : ℝ => linearPredictor X w j + ε)
        (gaussianReal 0 σε2) := fun j => (measurable_const_add _).aemeasurable
    rw [Measure.pi_map_pi hmap]
    simp_rw [gaussianReal_map_const_add, zero_add]
    have hgd : ∀ j, gaussianReal (linearPredictor X w j) σε2
        = volume.withDensity (gaussianPDF (linearPredictor X w j) σε2) :=
      fun j => gaussianReal_of_var_ne_zero _ hNoise.ne'
    simp_rw [hgd]
    have hwd : ∀ j, IsProbabilityMeasure
        (volume.withDensity (gaussianPDF (linearPredictor X w j) σε2)) := by
      intro j
      rw [← hgd j]
      infer_instance
    exact Measure.pi_withDensity (fun j => measurable_gaussianPDF _ _)
  · intro i
    exact posteriorMean_factor (posterior P X E σε2 γ β) γ β hγ i
  · intro hExact
    exact grex_eq_integral (posterior P X E σε2 γ β) Xtest γ β hγ hMean PPHat wHat
      hExact

end WantedExt.Biology.BayesianGReXWanted
