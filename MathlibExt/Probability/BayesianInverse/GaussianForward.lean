/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BayesianInverse.WellPosedness
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Bayesian stability for a Gaussian observation likelihood

The general theorem concerns a Gaussian **prior** and any normed observation group. Squaring
an arbitrary norm (for example a maximum norm) does not make a Gaussian noise likelihood.
The covariance specialization uses Euclidean observations and positive definite covariance `Σ`:
its potential is the usual `½ zᵀΣ⁻¹z`. The factor `1/√2` in the precision factor reconciles
this convention with the paper's squared weighted norm without an exterior half.
-/

@[expose] public section

namespace MathlibExt.Probability.BayesianInverse

open MeasureTheory ProbabilityTheory Filter Metric
open MathlibExt.Probability.HellingerDistance
open scoped ENNReal Topology

/-- For a probability prior and a measurable real potential with positive normalizing integral,
reweighting gives a probability measure absolutely continuous with respect to the prior. Its
Radon–Nikodym derivative is `exp (-Φ) / Z` almost everywhere with respect to the prior.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse, *Bayesian Parameter Identification for
Turing Systems on Stationary and Evolving Domains* (2019), Theorem 1, fixed-data density formula.
-/
theorem posterior_probability_and_density {P : Type*} [MeasurableSpace P] (μ : Measure P)
    [IsProbabilityMeasure μ] {Φ : P → ℝ} (hΦ : Measurable Φ) (hZ : 0 < normalizer μ Φ) :
    IsProbabilityMeasure (posterior μ Φ) ∧ posterior μ Φ ≪ μ ∧
      (posterior μ Φ).rnDeriv μ =ᵐ[μ]
        fun p ↦ ENNReal.ofReal (Real.exp (-Φ p) / normalizer μ Φ) := by
  have hi : Integrable (fun p ↦ Real.exp (-Φ p)) μ := by
    by_contra h
    exact hZ.ne' (integral_undef h)
  exact ⟨isProbabilityMeasure_posterior hi hZ, withDensity_absolutelyContinuous _ _,
    Measure.rnDeriv_withDensity μ (by fun_prop)⟩

/-- Let `μ` be a probability prior, `ν` a σ-finite reference measure on the data, and `Φ` a
jointly measurable real potential with positive normalizer `Z(y)` at every datum. For each
measurable parameter event `A` and each data event `B`, integrating `posterior(y)(A)` against
`Z(y) ν(dy)` on `B` gives the joint likelihood mass of `A × B`. When `exp (-Φ(p,·))` is the
observation density given `p`, this is the conditional distribution identity on rectangles.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Theorem 1; Dashti and Stuart,
*The Bayesian Approach to Inverse Problems*, Theorem 3.4.
-/
theorem posterior_rectangle {P Y : Type*} [MeasurableSpace P] [MeasurableSpace Y]
    (μ : Measure P) [IsProbabilityMeasure μ] (ν : Measure Y) [SigmaFinite ν] {Φ : P → Y → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (hZ : ∀ y, 0 < normalizer μ (fun p ↦ Φ p y))
    {A : Set P} (hA : MeasurableSet A) (B : Set Y) :
    ∫⁻ y in B, ENNReal.ofReal (normalizer μ (fun p ↦ Φ p y)) *
        posterior μ (fun p ↦ Φ p y) A ∂ν =
      ∫⁻ p in A, ∫⁻ y in B, ENNReal.ofReal (Real.exp (-Φ p y)) ∂ν ∂μ := by
  calc _ = ∫⁻ y in B, ∫⁻ p in A, ENNReal.ofReal (Real.exp (-Φ p y)) ∂μ ∂ν := by
          apply lintegral_congr
          intro y
          rw [posterior, withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply lintegral_congr
          intro p
          rw [← ENNReal.ofReal_mul (hZ y).le]
          congr 1
          field_simp [(hZ y).ne']
    _ = _ := (lintegral_lintegral_swap
      (f := fun p y ↦ ENNReal.ofReal (Real.exp (-Φ p y)))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)).aemeasurable).symm

private theorem integrable_likelihood {P : Type*} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f : P → ℝ} (hf : Measurable f) (h : ∀ p, 0 ≤ f p) :
    Integrable (fun p ↦ Real.exp (-f p)) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h p))

/-- Assume a probability law on a Borel parameter space, a continuous forward map into a normed
observation space, and finite prior second moment of the norm of that map. On each data ball of
radius `r ≥ 0`, the posteriors with potential `‖y - G p‖²` are Lipschitz in Hellinger distance.
Sources: derived here from the squared misfit in Campillo-Funollet, Venkataraman and Madzvamuse
(2019), Proposition 1, and the posterior perturbation estimate of Dashti and Stuart, *The Bayesian
Approach to Inverse Problems*, Theorem 4.5 (proof).
-/
theorem hellingerDist_squaredMisfit_of_integrable {P Y : Type*} [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup Y] (μ : Measure P)
    [IsProbabilityMeasure μ] {G : P → Y} (hG : Continuous G)
    (hi : Integrable (fun p ↦ ‖G p‖ ^ 2) μ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ 0, ∀ y y' : Y, ‖y‖ ≤ r → ‖y'‖ ≤ r →
      hellingerDist (posterior μ fun p ↦ ‖y - G p‖ ^ 2)
        (posterior μ fun p ↦ ‖y' - G p‖ ^ 2) ≤ C * ‖y - y'‖ := by
  let F (y : Y) (p : P) := ‖y - G p‖ ^ 2
  let A (p : P) := r + ‖G p‖
  have hA : Continuous A := continuous_const.add hG.norm
  have hF (y : Y) : Measurable (F y) := ((continuous_const.sub hG).norm.pow 2).measurable
  have hL (y : Y) := integrable_likelihood μ (hF y) (fun p ↦ sq_nonneg _)
  have hB := integrable_likelihood μ (hA.pow 2).measurable (fun p ↦ sq_nonneg _)
  let z := ∫ p, Real.exp (-(A p ^ 2)) ∂μ
  have hz : 0 < z := integral_exp_pos hB
  have hle (y : Y) (hy : ‖y‖ ≤ r) (p : P) : ‖y - G p‖ ≤ A p :=
    (norm_sub_le _ _).trans (add_le_add_left hy _)
  have hZ (y : Y) (hy : ‖y‖ ≤ r) : z ≤ normalizer μ (F y) := by
    refine integral_mono hB (hL y) fun p ↦ Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (hle y hy p) 2
  let M (p : P) := 2 * A p
  have hM : Continuous M := continuous_const.mul hA
  have hw : Integrable (fun p ↦ Real.exp (0 : ℝ) * (1 + M p ^ 2)) μ := by
    refine ((integrable_const (μ := μ) (1 + 8 * r ^ 2)).add (hi.const_mul 8)).mono'
      ((continuous_const.mul (continuous_const.add (hM.pow 2))).aestronglyMeasurable) ?_
    refine .of_forall fun p ↦ ?_
    simp only [Real.exp_zero, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 + M p ^ 2)]
    dsimp [M, A]
    nlinarith [sq_nonneg (r - ‖G p‖)]
  let W := ∫ p, Real.exp (0 : ℝ) * (1 + M p ^ 2) ∂μ
  refine ⟨√(W / (4 * z) + W ^ 2 / (2 * z ^ 2)), Real.sqrt_nonneg _, fun y y' hy hy' ↦ ?_⟩
  have hd (p : P) : |F y p - F y' p| ≤ M p * ‖y - y'‖ := by
    have hnorm : |‖y - G p‖ - ‖y' - G p‖| ≤ ‖y - y'‖ := by
      simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - G p) (y' - G p)
    dsimp [F]
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc _ ≤ (A p + A p) * ‖y - y'‖ := mul_le_mul
            (add_le_add (hle y hy p) (hle y' hy' p)) hnorm (abs_nonneg _)
            (add_nonneg (add_nonneg hr (norm_nonneg _)) (add_nonneg hr (norm_nonneg _)))
      _ = M p * ‖y - y'‖ := by dsimp [M]; ring
  have H := hellingerDist_posterior_le μ (hF y) (hF y') (M₁ := fun _ ↦ 0)
    measurable_const hM.measurable (fun p ↦ by simp [F]) (fun p ↦ by simp [F]) hd hw
    (W := W) le_rfl hz (hZ y hy) (hZ y' hy')
  simpa only [abs_of_nonneg (norm_nonneg _), mul_comm ‖y - y'‖] using H

/-- On a real separable Banach parameter space with its Borel Gaussian prior, suppose the forward
map into an arbitrary normed observation group is Lipschitz on every open ball about zero
and, for every `ε > 0`, satisfies `‖G p‖ ≤ exp (ε ‖p‖² + M)` for some `M` independent of `p`.
Then the squared-misfit posterior has positive normalizer, is a probability law at every datum,
and is Lipschitz in Hellinger distance on each bounded data ball.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 1; Stuart,
*Inverse problems: a Bayesian perspective* (2010), Theorem 4.2 (Hellinger formulation).
-/
theorem gaussian_squaredMisfit_wellPosed {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup Y] (μ : Measure U) [IsGaussian μ] {G : U → Y}
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖G p‖ ≤ Real.exp (ε * ‖p‖ ^ 2 + M))
    (hlip : ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K G (ball 0 r)) :
    (∀ y : Y, 0 < normalizer μ (fun p ↦ ‖y - G p‖ ^ 2) ∧
      IsProbabilityMeasure (posterior μ fun p ↦ ‖y - G p‖ ^ 2)) ∧
    ∀ r : ℝ, 0 ≤ r → ∃ C ≥ 0, ∀ y y' : Y, ‖y‖ ≤ r → ‖y'‖ ≤ r →
      hellingerDist (posterior μ fun p ↦ ‖y - G p‖ ^ 2)
        (posterior μ fun p ↦ ‖y' - G p‖ ^ 2) ≤ C * ‖y - y'‖ := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨K, hK⟩ := hlip (‖p‖ + 1) (by positivity)
    have hp : p ∈ ball (0 : U) (‖p‖ + 1) := by simp
    exact (hK.continuousOn p hp).continuousAt (isOpen_ball.mem_nhds hp)
  constructor
  · intro y
    have hi := integrable_likelihood μ ((continuous_const.sub hG).norm.pow 2).measurable
      (fun p ↦ sq_nonneg ‖y - G p‖)
    exact ⟨integral_exp_pos hi, isProbabilityMeasure_posterior hi (integral_exp_pos hi)⟩
  · obtain ⟨c, hc, hI⟩ := IsGaussian.exists_integrable_exp_sq μ
    obtain ⟨M, hM⟩ := hgrowth (c / 2) (by positivity)
    have hi : Integrable (fun p ↦ ‖G p‖ ^ 2) μ := by
      refine (hI.const_mul (Real.exp (M + M))).mono' (hG.norm.pow 2).aestronglyMeasurable ?_
      refine .of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ Real.exp (c / 2 * ‖p‖ ^ 2 + M) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hM p) 2
        _ = Real.exp (M + M) * Real.exp (c * ‖p‖ ^ 2) := by
              rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact fun r hr ↦ hellingerDist_squaredMisfit_of_integrable μ hG hi hr

open Matrix WithLp MetaMathlibExt
open scoped MatrixOrder

/-- For a real covariance matrix `S` on a finite set of coordinates, this is the Euclidean linear
map `W = (√2)⁻¹ (√S)⁻¹`. Positive definiteness is needed for its precision interpretation.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 1, weighted norm;
Dashti and Stuart, *The Bayesian Approach to Inverse Problems*, Gaussian likelihood convention.
-/
noncomputable def gaussianPrecisionFactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Real.sqrt 2)⁻¹ • toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹

/-- For positive definite real covariance `S` in finite-dimensional Euclidean space, the squared
norm of `Wz`, `W=(√2)⁻¹(√S)⁻¹`, is the Gaussian negative log likelihood `zᵀS⁻¹z/2` up to the
additive constant independent of the residual.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 1; the density
normalization is the one in `MetaMathlibExt.multivariateGaussian_eq_withDensity`.
-/
theorem norm_gaussianPrecisionFactor_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ ι) :
    ‖gaussianPrecisionFactor S z‖ ^ 2 = (ofLp z ⬝ᵥ S⁻¹ *ᵥ ofLp z) / 2 := by
  rw [gaussianPrecisionFactor, ContinuousLinearMap.smul_apply, norm_smul, mul_pow,
    norm_sq_sqrt_inv_apply hS, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- For a Borel Gaussian prior on a separable real Banach space and Euclidean data with positive
definite noise covariance `S`, set `W=(√2)⁻¹(√S)⁻¹`. Suppose `W ∘ G` is Lipschitz on parameter
balls and `‖W(G p)‖ ≤ exp (ε‖p‖²+M)` uniformly in `p` for each positive `ε` and some `M`.
With `Φ(p;y)=(y-Gp)ᵀS⁻¹(y-Gp)/2`, the posterior has positive normalizer and mass one for every
`y`, and on each ball `‖Wy‖ ≤ r` its Hellinger distance is bounded by `C ‖W(y-y')‖`.
Sources: Campillo-Funollet, Venkataraman and Madzvamuse (2019), Proposition 1; Stuart (2010),
Theorem 4.2. The determinant factor of the Gaussian density is constant in the parameter.
-/
theorem gaussian_covariance_wellPosed {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [Fintype ι] [DecidableEq ι] (μ : Measure U) [IsGaussian μ] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) {G : U → EuclideanSpace ℝ ι}
    (hg : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ p, ‖gaussianPrecisionFactor S (G p)‖ ≤
      Real.exp (ε * ‖p‖ ^ 2 + M))
    (hl : ∀ r : ℝ, 0 < r → ∃ K, LipschitzOnWith K (gaussianPrecisionFactor S ∘ G) (ball 0 r)) :
    let W := gaussianPrecisionFactor S
    let Φ := fun (y : EuclideanSpace ℝ ι) p ↦ (ofLp (y - G p) ⬝ᵥ S⁻¹ *ᵥ ofLp (y - G p)) / 2
    (∀ y, 0 < normalizer μ (Φ y) ∧ IsProbabilityMeasure (posterior μ (Φ y))) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ C ≥ 0, ∀ y y', ‖W y‖ ≤ r → ‖W y'‖ ≤ r →
        hellingerDist (posterior μ (Φ y)) (posterior μ (Φ y')) ≤ C * ‖W (y - y')‖ := by
  dsimp only
  obtain ⟨hprob, hdist⟩ := gaussian_squaredMisfit_wellPosed μ (G := gaussianPrecisionFactor S ∘ G)
    hg hl
  have he (y : EuclideanSpace ℝ ι) (p : U) :
      ‖gaussianPrecisionFactor S y - (gaussianPrecisionFactor S ∘ G) p‖ ^ 2 =
        (ofLp (y - G p) ⬝ᵥ S⁻¹ *ᵥ ofLp (y - G p)) / 2 := by
    rw [Function.comp_apply, ← map_sub, norm_gaussianPrecisionFactor_sq hS]
  refine ⟨fun y ↦ ?_, fun r hr ↦ ?_⟩
  · simpa only [he] using hprob (gaussianPrecisionFactor S y)
  · obtain ⟨C, hC, h⟩ := hdist r hr
    refine ⟨C, hC, fun y y' hy hy' ↦ ?_⟩
    simpa only [he, map_sub] using h (gaussianPrecisionFactor S y) (gaussianPrecisionFactor S y')
      hy hy'

end MathlibExt.Probability.BayesianInverse
