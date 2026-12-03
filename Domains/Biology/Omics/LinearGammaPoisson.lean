/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Distributions.SoftmaxGaussian
public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import MathlibExt.Probability.Distributions.GammaMoments
import Domains.Biology.Omics.PseudobulkGammaPoisson

/-!
# Linearly decoded Gamma–Poisson factor model

The rows of `W` act on a latent vector `z`. Their dot products are **logits**: it is
`softmax (W *ᵥ z)`, not `W *ᵥ z`, that gives the vector of positive Gamma means. We use
one observation, a single batch, no batch normalization and no zero inflation. The nonlinear
variational encoder approximates a posterior; it is not part of the generative law.

Source: V. Svensson, A. Gayoso, N. Yosef and L. Pachter, *Interpretable factor models of
single-cell RNA-seq via variational autoencoders*, Bioinformatics 36 (2020), 3418–3421,
§2, https://doi.org/10.1093/bioinformatics/btaa169. The softmax comes from the first display;
the linear map in the second supplies its logits (here in column-vector notation). The underlying
scVI model is from R. Lopez et al., *Deep generative modeling for single-cell transcriptomics*,
Nature Methods 15 (2018), 1053–1058, https://doi.org/10.1038/s41592-018-0229-2.
The model and `conditionalCounts_eq_pi` are distributional statements, not fitting procedures.
`count_moments` gives the conditional mean and variance; `log_ratio`, `model_shift` and
`proportions_eq_iff` describe which loading contrasts the decoder can distinguish.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.LinearGammaPoisson

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

variable {G D : Type*} [Fintype G] [Nonempty G] [Fintype D]

-- Normalized proportions given the factor scores; every row of W is one output.
-- The simplex-valued softmax enforces a nonempty output set before taking its weights.
def proportions (W : Matrix G D ℝ) (z : D → ℝ) : G → ℝ :=
  fun g => (Real.softmaxDist (W *ᵥ z)).weights g

lemma proportions_apply (W : Matrix G D ℝ) (z : D → ℝ) (g : G) :
    proportions W z g = Real.softmax (W *ᵥ z) g := Real.softmaxDist_weights _ _

theorem proportions_pos (W : Matrix G D ℝ) (z : D → ℝ) (g : G) :
    0 < proportions W z g := by rw [proportions_apply]; exact Real.softmax_pos _ _

theorem sum_proportions (W : Matrix G D ℝ) (z : D → ℝ) :
    ∑ g, proportions W z g = 1 := by simp only [proportions_apply, Real.sum_softmax]

/-- For real loadings on finite output and factor sets, with at least one output, let
`μ = softmax (W *ᵥ z)` at a fixed score vector `z`. For any outputs `g, h`, their log-ratio
`log (μ g / μ h)` is the dot product of the row difference `W g - W h` with `z`. -/
theorem log_ratio (W : Matrix G D ℝ) (z : D → ℝ) (g h : G) :
    Real.log (proportions W z g / proportions W z h) = (W g - W h) ⬝ᵥ z := by
  rw [Real.log_div (proportions_pos _ _ _).ne' (proportions_pos _ _ _).ne', proportions_apply,
    proportions_apply, Real.log_softmax, Real.log_softmax, sub_dotProduct, mulVec_apply,
    mulVec_apply]
  change ((W g ⬝ᵥ z) - Real.logSumExp (W *ᵥ z)) -
    ((W h ⬝ᵥ z) - Real.logSumExp (W *ᵥ z)) = _
  ring

/-- On finite sets of factors and outputs (with at least one output), let the proportions be
`softmax (W *ᵥ z)`. Increasing factor `d` by one and holding all other scores fixed adds
`W g d - W h d` to the log-ratio of outputs `g` and `h`, for any real loading matrix `W`. -/
theorem log_ratio_step [DecidableEq D] (W : Matrix G D ℝ) (z : D → ℝ) (g h : G) (d : D) :
    Real.log (proportions W (z + Pi.single d 1) g / proportions W (z + Pi.single d 1) h) =
      Real.log (proportions W z g / proportions W z h) + (W g d - W h d) := by
  rw [log_ratio, log_ratio, dotProduct_add, dotProduct_single_one, Pi.sub_apply]

theorem proportions_shift (W : Matrix G D ℝ) (c z : D → ℝ) :
    proportions (fun g => W g + c) z = proportions W z := by
  funext g
  rw [proportions_apply (fun i => W i + c) z g, proportions_apply W z g]
  change Real.softmax (fun i => (W i + c) ⬝ᵥ z) g = _
  simp_rw [add_dotProduct]
  exact Real.softmax_add_const (W *ᵥ z) (c ⬝ᵥ z) g

-- A positive real shape, with no integrality restriction on inverse dispersion.
abbrev Shape := Set.Ioi (0 : ℝ)

-- Sample V as μ times a mean-one Gamma. This also makes the dependence on μ measurable.
def intensityKernel (θ : Shape) : Kernel (ℝ × ℝ) ℝ :=
  (Kernel.deterministic Prod.fst measurable_fst ×ₖ
    Kernel.const (ℝ × ℝ) (gammaMeasure θ θ)).map (fun p => p.1 * p.2)

instance (θ : Shape) : IsMarkovKernel (intensityKernel θ) := by
  have := isProbabilityMeasure_gammaMeasure θ.property θ.property
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

theorem intensityKernel_apply (θ : Shape) {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    intensityKernel θ (μ, s) = gammaMeasure θ (θ / μ) := by
  have := isProbabilityMeasure_gammaMeasure θ.property θ.property
  rw [intensityKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact gammaMeasure_map_const_mul θ.property θ.property hμ

-- At depth s and intensity v, draw a Poisson count of mean sv. The positive part only
-- extends the kernel away from the support of the model.
def observationKernel : Kernel ((ℝ × ℝ) × ℝ) ℕ :=
  poissonMeasureKernel.comap (fun p => (p.1.2 * p.2).toNNReal) (by fun_prop)

instance : IsMarkovKernel observationKernel := by unfold observationKernel; infer_instance

-- Conditional distribution of one intensity/count pair, at (decoded proportion, depth).
def pairKernel (θ : Shape) : Kernel (ℝ × ℝ) (ℝ × ℕ) := intensityKernel θ ⊗ₖ observationKernel

instance (θ : Shape) : IsMarkovKernel (pairKernel θ) := by unfold pairKernel; infer_instance

-- For positive proportions the first projection really has mean μ, not rate μ.
theorem pairKernel_fst (θ : Shape) {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    (pairKernel θ (μ, s)).fst = gammaMeasure θ (θ / μ) := by
  rw [pairKernel, Kernel.compProd_apply_eq_compProd_sectR, Measure.fst_compProd,
    intensityKernel_apply _ hμ]

theorem intensity_mean (θ : Shape) {μ : ℝ} (hμ : 0 < μ) (s : ℝ) :
    ∫ v, v ∂(pairKernel θ (μ, s)).fst = μ := by
  rw [pairKernel_fst _ hμ, integral_id_gammaMeasure θ.property (div_pos θ.property hμ),
    div_div_cancel₀ θ.property.ne']

theorem observationKernel_apply (μ s v : ℝ) :
    observationKernel ((μ, s), v) = poissonMeasure (s * v).toNNReal := rfl

theorem pairKernel_snd (θ : Shape) {μ s : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s) :
    (pairKernel θ (μ, s)).snd = negBinomialMeasure θ (s * μ) := by
  rw [pairKernel, Kernel.compProd_apply_eq_compProd_sectR, Measure.snd_compProd,
    intensityKernel_apply _ hμ]
  have h := PseudobulkGammaPoisson.negBinomialMeasure_eq_comp (inv_pos.mpr θ.property) hμ hs
  have hk : observationKernel.sectR (μ, s) = PseudobulkGammaPoisson.subjectPoissonKernel s := by
    ext1 v
    rw [Kernel.sectR_apply, observationKernel, PseudobulkGammaPoisson.subjectPoissonKernel,
      Kernel.comap_apply, Kernel.comap_apply]
  rw [hk]
  simpa only [PseudobulkGammaPoisson.subjectLaw, inv_inv, mul_inv, ← div_eq_inv_mul] using h.symm

-- Products of pair laws are taken at fixed (z,s), not after integrating out the latent state.
def conditionalPairs (W : Matrix G D ℝ) (θ : G → Shape) :
    Kernel ((D → ℝ) × ℝ) (G → ℝ × ℕ) where
  toFun p := Measure.pi fun g => pairKernel (θ g) (proportions W p.1 g, p.2)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi
    rintro _ ⟨sets, hsets, rfl⟩
    simp only [Measure.pi_pi]
    refine Finset.measurable_prod _ fun g _ =>
      ((pairKernel (θ g)).measurable_coe (hsets g (Set.mem_univ g))).comp ?_
    simp only [proportions_apply, Real.softmax, Matrix.mulVec, dotProduct]
    fun_prop

instance (W : Matrix G D ℝ) (θ : G → Shape) : IsMarkovKernel (conditionalPairs W θ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

/-- **Linearly decoded Gamma–Poisson factor model**, for one observation. The latent scores
have independent standard normal coordinates by default and are independent of the lognormal
count depth (log-mean `a`, log-variance `b`). Given scores `z` and depth `s`, each output
independently draws an intensity from Gamma with positive shape `θ g` and mean
`softmax (W *ᵥ z) g`, then a Poisson count of mean `s` times that intensity. The law retains
the scores, depth, intensities and counts. A different score law `Z` can be supplied: for
example, `softmaxLaw (iidGaussianScores D)` gives simplex-valued scores for nonempty `D`. -/
def model (W : Matrix G D ℝ) (θ : G → Shape) (a : ℝ) (b : ℝ≥0)
    (Z : ProbabilityMeasure (D → ℝ) := iidGaussianScores D) :
    Measure (((D → ℝ) × ℝ) × (G → ℝ × ℕ)) :=
  ((Z : Measure (D → ℝ)).prod (logNormalMeasure a b)) ⊗ₘ conditionalPairs W θ

instance (W : Matrix G D ℝ) (θ : G → Shape) (a : ℝ) (b : ℝ≥0)
    (Z : ProbabilityMeasure (D → ℝ)) : IsProbabilityMeasure (model W θ a b Z) := by
  unfold model
  infer_instance

theorem model_prior (W : Matrix G D ℝ) (θ : G → Shape) (a : ℝ) (b : ℝ≥0)
    (Z : ProbabilityMeasure (D → ℝ)) :
    (model W θ a b Z).fst = (Z : Measure (D → ℝ)).prod (logNormalMeasure a b) :=
  Measure.fst_compProd ..

/-- For finite factors and a nonempty finite output set, adding the same real vector to every
loading row leaves the entire joint law of scores, depth, intensities and counts unchanged.
The score prior is any probability law, the Gamma shapes are positive, and the lognormal
depth can have any log-mean and any nonnegative log-variance. -/
theorem model_shift (W : Matrix G D ℝ) (θ : G → Shape) (a : ℝ) (b : ℝ≥0)
    (Z : ProbabilityMeasure (D → ℝ)) (c : D → ℝ) :
    model (fun g => W g + c) θ a b Z = model W θ a b Z := by
  unfold model
  congr 1
  ext1 p
  change Measure.pi (fun g => pairKernel (θ g) (proportions _ p.1 g, p.2)) = _
  rw [proportions_shift]
  rfl

-- The observed count vector at fixed scores and depth forgets all intensities.
def conditionalCounts (W : Matrix G D ℝ) (θ : G → Shape) (z : D → ℝ) (s : ℝ) :
    Measure (G → ℕ) := (conditionalPairs W θ (z, s)).map (fun x g => (x g).2)

/-- At fixed scores and depth the projected count law is the product of negative binomial
laws, with size `θ g` and mean `s * proportions W z g`. The equality also holds for the
zero-depth boundary of the conditional kernel; the full model samples positive depth a.s. -/
theorem conditionalCounts_eq_pi (W : Matrix G D ℝ) (θ : G → Shape) (z : D → ℝ)
    {s : ℝ} (hs : 0 ≤ s) : conditionalCounts W θ z s =
      Measure.pi (fun g => negBinomialMeasure (θ g) (s * proportions W z g)) := by
  let ν := fun g => pairKernel (θ g) (proportions W z g, s)
  have (g : G) : IsProbabilityMeasure (ν g) := inferInstanceAs (IsProbabilityMeasure
    (pairKernel (θ g) (proportions W z g, s)))
  change (Measure.pi ν).map (fun x g => (x g).2) = _
  rw [Measure.pi_map_pi (μ := ν) (f := fun _ => (Prod.snd : ℝ × ℕ → ℕ))
    (hμ := fun _ => inferInstance) (fun _ => measurable_snd.aemeasurable)]
  congr 1
  funext g
  exact pairKernel_snd _ (proportions_pos _ _ g) hs

/-- In a linearly decoded Gamma–Poisson model with finite factors, a nonempty finite set
of outputs and positive Gamma shapes, the output counts are mutually independent under the
conditional law at each fixed score vector `z` and depth `s ≥ 0`. This is not a claim of
independence after marginalizing over `z` and `s`. -/
theorem independent_counts (W : Matrix G D ℝ) (θ : G → Shape) (z : D → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    iIndepFun (fun g (y : G → ℕ) => y g) (conditionalCounts W θ z s) := by
  rw [conditionalCounts_eq_pi _ _ _ hs]
  have (g : G) := isProbabilityMeasure_negBinomialMeasure (θ g).property
    (mul_nonneg hs (proportions_pos W z g).le)
  exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

/-- For finite factors and a nonempty finite set of outputs with positive Gamma shapes,
fix scores `z` and depth `s ≥ 0`. Under the conditional count law, output `g` has mean
`m = s * softmax (W *ᵥ z) g` and variance `m + m² / θ g`, where `θ g` is its shape. -/
theorem count_moments (W : Matrix G D ℝ) (θ : G → Shape) (z : D → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (g : G) :
    let m := s * proportions W z g
    (∫ y, (y g : ℝ) ∂conditionalCounts W θ z s) = m ∧
      variance (fun y => (y g : ℝ)) (conditionalCounts W θ z s) = m + m ^ 2 / θ g := by
  let m := fun i => s * proportions W z i
  have hm i : 0 ≤ m i := mul_nonneg hs (proportions_pos _ _ _).le
  let ν := fun i => negBinomialMeasure (θ i) (m i)
  have (i : G) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_negBinomialMeasure
    (θ i).property (hm i)
  rw [conditionalCounts_eq_pi _ _ _ hs]
  have he := measurePreserving_eval ν g
  have hmean := integral_negBinomialMeasure (θ g).property (hm g)
  refine ⟨(he.hasLaw.integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)).trans hmean, ?_⟩
  have hv := (integrable_and_integral_negBinomialMeasure_of_hasSum (θ g).property (hm g)
    (fun k => sq_nonneg (k : ℝ)) (hasSum_sq_negBinomialReal (θ g).property (hm g)))
  refine (he.variance_fun_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)).trans ?_
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 hv.1)]
  change (∫ k : ℕ, (k : ℝ) ^ 2 ∂ν g) - (∫ k : ℕ, (k : ℝ) ∂ν g) ^ 2 = _
  exact (congrArg₂ (fun x y : ℝ => x - y ^ 2) hv.2 hmean).trans (add_sub_cancel_right ..)

/-- With fixed latent coordinates, the decoders agree at every score vector if and only if all
loading rows differ by the same vector. This does not identify a latent basis from counts. -/
theorem proportions_eq_iff (W W' : Matrix G D ℝ) :
    (∀ z, proportions W' z = proportions W z) ↔ ∃ c : D → ℝ, ∀ g, W' g = W g + c := by
  classical
  constructor
  · intro h
    let r : G := Classical.choice ‹Nonempty G›
    refine ⟨W' r - W r, fun g => ?_⟩
    funext d
    have he := log_ratio W' (Pi.single d 1) g r
    rw [h, log_ratio, dotProduct_single_one, dotProduct_single_one] at he
    simp only [Pi.sub_apply] at he
    change W' g d = W g d + (W' r d - W r d)
    linarith
  · rintro ⟨c, hc⟩ z
    have hw : W' = fun g => W g + c := funext hc
    rw [hw, proportions_shift]

-- The model never uses nonpositive depths, including for a degenerate lognormal prior.
theorem depth_pos (W : Matrix G D ℝ) (θ : G → Shape) (a : ℝ) (b : ℝ≥0)
    (Z : ProbabilityMeasure (D → ℝ)) : ∀ᵐ x ∂model W θ a b Z, 0 < x.1.2 := by
  apply Measure.ae_compProd_of_ae_fst _ (measurableSet_lt measurable_const measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
  apply ae_of_all _ fun _ => ?_
  rw [ae_iff]
  simp only [not_lt]
  exact logNormalMeasure_Iic_zero a b

end Domains.Biology.Omics.LinearGammaPoisson
