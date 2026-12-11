/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure


/-!
# Global Bayes factor for rare-variant association

This module defines logistic model likelihoods, model and parameter priors, evidences,
posterior alternative probability, model-size expectations, and coefficient covariances.
It proves the global mixture and posterior identities, properness of the truncated
shared-variance prior, conditional and marginal covariance bounds, and the independent
model-selection formulas under the hypotheses of the global theorem.

Source: F. Liang and M. Xiong, *Bayesian detection of causal rare variants under posterior
consistency*, PLoS ONE 8(7):e69633 (2013), equations 1–4 and Methods (priors, Bayes factor
estimation, rare variant detection), https://doi.org/10.1371/journal.pone.0069633.
-/

@[expose] public section

namespace WantedExt.Biology.RareVariantGlobalBayesFactorWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Intercept, covariate coefficients, and variant coefficients. -/
abbrev Parameters (p k : ℕ) := (ℝ × (Fin k → ℝ)) × (Fin p → ℝ)

/-- Independent binary observations under the subset-specific logistic regression. -/
noncomputable def logisticLikelihood (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (γ : Finset (Fin p)) (θ : Parameters p k) : ℝ :=
  ∏ i, let q := Real.sigmoid (θ.1.1 + ∑ l, z i l * θ.1.2 l +
    ∑ j ∈ γ, (x i j).val * θ.2 j)
    if y i then q else 1 - q

/-- The inverse-gamma variance law, conditioned on a bounded positive interval. -/
noncomputable def variancePrior (shape rate lower upper : ℝ) : Measure ℝ :=
  cond (Measure.map (fun t : ℝ => t⁻¹) (gammaMeasure shape rate))
    (Set.Icc lower upper)

/-- Given the shared variance, included coefficients are independent centered Gaussians;
excluded coefficients vanish. -/
noncomputable def gaussianCoefficientPrior (p : ℕ) (γ : Finset (Fin p))
    (σ2 : ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi fun j => if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac 0

/-- The Gaussian covariate prior, including the intercept as the constant covariate. -/
noncomputable def gaussianCovariatePrior (k : ℕ) (σ2 : ℝ) :
    Measure (ℝ × (Fin k → ℝ)) :=
  (gaussianReal 0 σ2.toNNReal).prod (Measure.pi fun _ : Fin k => gaussianReal 0 σ2.toNNReal)

/-- Draw one latent variance shared by the covariate and included variant coefficients. -/
noncomputable def parameterPrior (p k : ℕ) (shape rate lower upper : ℝ)
    (γ : Finset (Fin p)) : Measure (Parameters p k) :=
  (variancePrior shape rate lower upper).bind fun σ2 =>
    (gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)

/-- The independent variant-inclusion prior on subsets. -/
noncomputable def modelWeight (p : ℕ) (r : Fin p → ℝ) (γ : Finset (Fin p)) : ℝ :=
  ∏ j, if j ∈ γ then r j else 1 - r j

/-- The model prior conditional on at least one included variant. -/
noncomputable def alternativeWeight (p : ℕ) (r : Fin p → ℝ)
    (γ : Finset (Fin p)) : ℝ :=
  if γ = ∅ then 0 else modelWeight p r γ / (1 - modelWeight p r ∅)

/-- Joint law of the model label and its parameters under the alternative. -/
noncomputable def alternativePrior (p k : ℕ) (w : Finset (Fin p) → ℝ)
    (μ : Finset (Fin p) → Measure (Parameters p k)) :
    Measure (Finset (Fin p) × Parameters p k) :=
  ∑ γ, ENNReal.ofReal (w γ) • (Measure.dirac γ).prod (μ γ)

/-- Marginal likelihood of one logistic model, integrating out its parameters. -/
noncomputable def modelEvidence (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (γ : Finset (Fin p)) : ℝ :=
  ∫ θ, logisticLikelihood p n k x z y γ θ ∂μ γ

/-- Marginal likelihood under the nonempty-model alternative. -/
noncomputable def alternativeEvidence (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (w : Finset (Fin p) → ℝ) (μ : Finset (Fin p) → Measure (Parameters p k)) : ℝ :=
  ∫ s, logisticLikelihood p n k x z y s.1 s.2
    ∂alternativePrior p k w μ

/-- Prior on the hypothesis, model label, and regression parameters. `false` is the null. -/
noncomputable def hypothesisPrior (p k : ℕ) (w : Finset (Fin p) → ℝ)
    (μ : Finset (Fin p) → Measure (Parameters p k)) (π₀ : ℝ) :
    Measure (Bool × (Finset (Fin p) × Parameters p k)) :=
  ENNReal.ofReal π₀ • (Measure.dirac false).prod
    ((Measure.dirac ∅).prod (μ ∅)) +
  ENNReal.ofReal (1 - π₀) • (Measure.dirac true).prod
    (alternativePrior p k w μ)

/-- Posterior mass of the alternative, obtained by likelihood weighting the joint prior. -/
noncomputable def alternativePosterior (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (w : Finset (Fin p) → ℝ) (μ : Finset (Fin p) → Measure (Parameters p k)) (π₀ : ℝ) : ℝ :=
  (∫ s, if s.1 then logisticLikelihood p n k x z y s.2.1 s.2.2 else 0
    ∂hypothesisPrior p k w μ π₀) /
  (∫ s, logisticLikelihood p n k x z y s.2.1 s.2.2
    ∂hypothesisPrior p k w μ π₀)

/-- Expected number of included variants before conditioning on the alternative. -/
noncomputable def expectedModelSize (p : ℕ) (r : Fin p → ℝ) : ℝ :=
  ∑ γ : Finset (Fin p), modelWeight p r γ * γ.card

/-- Conditional prior covariance of the coefficients selected by `γ`. -/
noncomputable def coefficientCovariance (p : ℕ) (γ : Finset (Fin p)) (σ2 : ℝ) :
    Matrix γ γ ℝ :=
  fun i j => covariance (fun β => β i.val) (fun β => β j.val)
    (gaussianCoefficientPrior p γ σ2)

/-- Prior covariance after integrating out the one shared latent variance. -/
noncomputable def marginalCoefficientCovariance (p k : ℕ) (shape rate lower upper : ℝ)
    (γ : Finset (Fin p)) : Matrix γ γ ℝ :=
  fun i j => covariance (fun θ => θ.2 i.val) (fun θ => θ.2 j.val)
    (parameterPrior p k shape rate lower upper γ)

private lemma likelihood_pos (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool) (γ : Finset (Fin p))
    (θ : Parameters p k) : 0 < logisticLikelihood p n k x z y γ θ := by
  apply Finset.prod_pos
  intro i _
  dsimp
  split
  · exact Real.sigmoid_pos _
  · exact sub_pos.mpr (Real.sigmoid_lt_one _)

private lemma likelihood_le_one (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool) (γ : Finset (Fin p))
    (θ : Parameters p k) : logisticLikelihood p n k x z y γ θ ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i _
    dsimp
    split
    · exact Real.sigmoid_nonneg _
    · exact sub_nonneg.mpr (Real.sigmoid_le_one _)
  · intro i _
    dsimp
    split
    · exact Real.sigmoid_le_one _
    · exact sub_le_self _ (Real.sigmoid_nonneg _)

private lemma likelihood_continuous (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool) (γ : Finset (Fin p)) :
    Continuous (logisticLikelihood p n k x z y γ) := by
  unfold logisticLikelihood
  apply continuous_finsetProd
  intro i _
  dsimp
  split <;> fun_prop

private lemma modelWeight_split (p : ℕ) (r : Fin p → ℝ) (γ : Finset (Fin p)) :
    modelWeight p r γ = (∏ j ∈ γ, r j) *
      ∏ j ∈ (Finset.univ : Finset (Fin p)) \ γ, (1 - r j) := by
  classical
  have h₁ : Finset.univ.filter (fun j : Fin p => j ∈ γ) = γ := by ext j; simp
  have h₂ : Finset.univ.filter (fun j : Fin p => j ∉ γ) = Finset.univ \ γ := by
    ext j; simp
  simp only [modelWeight, Finset.prod_ite, h₁, h₂]

private lemma modelWeight_nonneg (p : ℕ) (r : Fin p → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1) (γ : Finset (Fin p)) :
    0 ≤ modelWeight p r γ := by
  apply Finset.prod_nonneg
  intro j _
  split
  · exact (hr j).1
  · exact sub_nonneg.mpr (hr j).2

private lemma modelWeight_sum (p : ℕ) (r : Fin p → ℝ) :
    ∑ γ : Finset (Fin p), modelWeight p r γ = 1 := by
  classical
  have h := Finset.prod_add r (fun j => 1 - r j) Finset.univ
  have hpow : (Finset.univ : Finset (Fin p)).powerset = Finset.univ := by
    ext γ; simp
  rw [hpow] at h
  simpa only [add_sub_cancel, Finset.prod_const_one, ← modelWeight_split] using h.symm

private lemma likelihood_integrable (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool) (γ : Finset (Fin p))
    (ν : Measure (Parameters p k)) [IsFiniteMeasure ν] :
    Integrable (logisticLikelihood p n k x z y γ) ν := by
  refine (integrable_const (1 : ℝ)).mono'
    (likelihood_continuous p n k x z y γ).measurable.aestronglyMeasurable ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_of_pos (likelihood_pos p n k x z y γ θ)]
  exact likelihood_le_one p n k x z y γ θ

private lemma modelEvidence_pos (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (γ : Finset (Fin p)) :
    0 < modelEvidence p n k x z y μ γ := by
  let := hμ γ
  rw [modelEvidence, integral_pos_iff_support_of_nonneg
    (fun θ => (likelihood_pos p n k x z y γ θ).le)
    (likelihood_integrable p n k x z y γ (μ γ))]
  have hs : Function.support (logisticLikelihood p n k x z y γ) = Set.univ := by
    ext θ
    simp [(likelihood_pos p n k x z y γ θ).ne']
  simp [hs]

private lemma jointLikelihood_measurable (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool) :
    Measurable (fun s : Finset (Fin p) × Parameters p k =>
      logisticLikelihood p n k x z y s.1 s.2) :=
  measurable_from_prod_countable_right fun γ =>
    (likelihood_continuous p n k x z y γ).measurable

private lemma jointLikelihood_integrable (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (ν : Measure (Finset (Fin p) × Parameters p k)) [IsFiniteMeasure ν] :
    Integrable (fun s => logisticLikelihood p n k x z y s.1 s.2) ν := by
  refine (integrable_const (1 : ℝ)).mono'
    (jointLikelihood_measurable p n k x z y).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_pos (likelihood_pos p n k x z y s.1 s.2)]
  exact likelihood_le_one p n k x z y s.1 s.2

private lemma alternativeEvidence_eq_sum (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) :
    alternativeEvidence p n k x z y w μ =
      ∑ γ, w γ * modelEvidence p n k x z y μ γ := by
  let (γ : Finset (Fin p)) := hμ γ
  unfold alternativeEvidence alternativePrior
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro γ _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw γ), integral_prod]
    · simp [modelEvidence]
    · exact jointLikelihood_integrable p n k x z y _
  · intro γ _
    exact (jointLikelihood_integrable p n k x z y _).smul_measure ENNReal.ofReal_ne_top

private lemma bayesFactor_mixture (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwnull : w ∅ = 0) :
    alternativeEvidence p n k x z y w μ / modelEvidence p n k x z y μ ∅ =
      ∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => γ ≠ ∅),
        w γ * (modelEvidence p n k x z y μ γ / modelEvidence p n k x z y μ ∅) := by
  classical
  rw [alternativeEvidence_eq_sum p n k x z y μ hμ w hw, Finset.sum_div,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro γ _
  by_cases hγ : γ = ∅
  · simp [hγ, hwnull]
  · simp [hγ, mul_div_assoc]

private lemma alternativePrior_probability (p k : ℕ)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwsum : ∑ γ, w γ = 1) :
    IsProbabilityMeasure (alternativePrior p k w μ) := by
  let (γ : Finset (Fin p)) := hμ γ
  constructor
  calc
    alternativePrior p k w μ Set.univ = ∑ γ, ENNReal.ofReal (w γ) := by
      simp [alternativePrior]
    _ = ENNReal.ofReal (∑ γ, w γ) :=
      (ENNReal.ofReal_sum_of_nonneg (fun γ _ => hw γ)).symm
    _ = 1 := by simp [hwsum]

private lemma alternativeEvidence_pos (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwsum : ∑ γ, w γ = 1) :
    0 < alternativeEvidence p n k x z y w μ := by
  let := alternativePrior_probability p k μ hμ w hw hwsum
  unfold alternativeEvidence
  rw [integral_pos_iff_support_of_nonneg
    (fun s : Finset (Fin p) × Parameters p k => (likelihood_pos p n k x z y s.1 s.2).le)
    (jointLikelihood_integrable p n k x z y (alternativePrior p k w μ))]
  have hs : Function.support (fun s : Finset (Fin p) × Parameters p k =>
      logisticLikelihood p n k x z y s.1 s.2) = Set.univ := by
    ext s
    simp [(likelihood_pos p n k x z y s.1 s.2).ne']
  simp [hs]

private lemma denominator_pos (a b π₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1) : 0 < π₀ * a + (1 - π₀) * b := by
  rcases hπ₀.1.eq_or_lt with h | h
  · simpa [← h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos h ha)
      (mul_nonneg (sub_nonneg.mpr hπ₀.2) hb.le)

private lemma hypothesisLikelihood_integrable (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (ν : Measure (Bool × (Finset (Fin p) × Parameters p k))) [IsFiniteMeasure ν] :
    Integrable (fun s => logisticLikelihood p n k x z y s.2.1 s.2.2) ν := by
  refine (integrable_const (1 : ℝ)).mono'
    ((jointLikelihood_measurable p n k x z y).comp measurable_snd).aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_of_pos (likelihood_pos p n k x z y s.2.1 s.2.2)]
  exact likelihood_le_one p n k x z y s.2.1 s.2.2

private lemma alternativeIndicator_integrable (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (ν : Measure (Bool × (Finset (Fin p) × Parameters p k))) [IsFiniteMeasure ν] :
    Integrable (fun s => if s.1 then logisticLikelihood p n k x z y s.2.1 s.2.2 else 0)
      ν := by
  have hm : Measurable (fun s : Bool × (Finset (Fin p) × Parameters p k) =>
      if s.1 then logisticLikelihood p n k x z y s.2.1 s.2.2 else 0) := by
    apply measurable_from_prod_countable_right
    intro b
    cases b
    · exact measurable_const
    · exact jointLikelihood_measurable p n k x z y
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with s
  split
  · rw [Real.norm_eq_abs, abs_of_pos (likelihood_pos p n k x z y s.2.1 s.2.2)]
    exact likelihood_le_one p n k x z y s.2.1 s.2.2
  · simp

private lemma posterior_bayesFactor (p n k : ℕ) (x : Fin n → Fin p → Fin 3)
    (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwsum : ∑ γ, w γ = 1) (π₀ : ℝ)
    (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1) :
    alternativePosterior p n k x z y w μ π₀ =
      (1 - π₀) * (alternativeEvidence p n k x z y w μ / modelEvidence p n k x z y μ ∅) /
        (π₀ + (1 - π₀) *
          (alternativeEvidence p n k x z y w μ / modelEvidence p n k x z y μ ∅)) := by
  let (γ : Finset (Fin p)) := hμ γ
  let := alternativePrior_probability p k μ hμ w hw hwsum
  have hn := hypothesisLikelihood_integrable p n k x z y
    ((Measure.dirac false).prod ((Measure.dirac ∅).prod (μ ∅)))
  have ha := hypothesisLikelihood_integrable p n k x z y
    ((Measure.dirac true).prod (alternativePrior p k w μ))
  have hni := alternativeIndicator_integrable p n k x z y
    ((Measure.dirac false).prod ((Measure.dirac ∅).prod (μ ∅)))
  have hai := alternativeIndicator_integrable p n k x z y
    ((Measure.dirac true).prod (alternativePrior p k w μ))
  have hd : (∫ s, logisticLikelihood p n k x z y s.2.1 s.2.2
      ∂hypothesisPrior p k w μ π₀) =
      π₀ * modelEvidence p n k x z y μ ∅ +
        (1 - π₀) * alternativeEvidence p n k x z y w μ := by
    unfold hypothesisPrior
    rw [integral_add_measure (hn.smul_measure ENNReal.ofReal_ne_top)
      (ha.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_prod _ hn, integral_prod _ ha]
    simp only [integral_dirac, ENNReal.toReal_ofReal hπ₀.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hπ₀.2), smul_eq_mul]
    rw [integral_prod _ (jointLikelihood_integrable p n k x z y _)]
    simp [modelEvidence, alternativeEvidence]
  have hnum : (∫ s, if s.1 then logisticLikelihood p n k x z y s.2.1 s.2.2 else 0
      ∂hypothesisPrior p k w μ π₀) =
      (1 - π₀) * alternativeEvidence p n k x z y w μ := by
    unfold hypothesisPrior
    rw [integral_add_measure (hni.smul_measure ENNReal.ofReal_ne_top)
      (hai.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_prod _ hni, integral_prod _ hai]
    simp [alternativeEvidence, ENNReal.toReal_ofReal (sub_nonneg.mpr hπ₀.2)]
  have hm₀ := modelEvidence_pos p n k x z y μ hμ ∅
  have hm₁ := alternativeEvidence_pos p n k x z y μ hμ w hw hwsum
  have hden := denominator_pos _ _ π₀ hm₀ hm₁ hπ₀
  rw [alternativePosterior, hnum, hd]
  field_simp

private lemma alternativeWeight_nonneg (p : ℕ) (r : Fin p → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) 1)
    (hH₁ : 0 < 1 - modelWeight p r ∅) (γ : Finset (Fin p)) :
    0 ≤ alternativeWeight p r γ := by
  unfold alternativeWeight
  split
  · exact le_rfl
  · exact div_nonneg (modelWeight_nonneg p r hr γ) hH₁.le

private lemma alternativeWeight_sum (p : ℕ) (r : Fin p → ℝ)
    (hH₁ : 0 < 1 - modelWeight p r ∅) : ∑ γ, alternativeWeight p r γ = 1 := by
  classical
  have hs : (∑ γ : Finset (Fin p), if γ = ∅ then 0 else modelWeight p r γ) =
      1 - modelWeight p r ∅ := by
    have he : (∑ γ : Finset (Fin p), modelWeight p r γ) =
        modelWeight p r ∅ + ∑ γ : Finset (Fin p),
          if γ = ∅ then 0 else modelWeight p r γ := by
      calc
        (∑ γ : Finset (Fin p), modelWeight p r γ) =
            ∑ γ : Finset (Fin p), ((if γ = ∅ then modelWeight p r γ else 0) +
              (if γ = ∅ then 0 else modelWeight p r γ)) := by
          apply Finset.sum_congr rfl
          intro γ _
          split <;> simp
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [modelWeight_sum] at he
    linarith
  calc
    (∑ γ, alternativeWeight p r γ) =
        (∑ γ : Finset (Fin p), if γ = ∅ then 0 else modelWeight p r γ) /
          (1 - modelWeight p r ∅) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro γ _
      unfold alternativeWeight
      split <;> simp
    _ = 1 := by rw [hs, div_self hH₁.ne']

private lemma modelWeight_event (p : ℕ) (r : Fin p → ℝ)
    (s t : Finset (Fin p)) (hst : Disjoint s t) :
    (∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter
      (fun γ => s ⊆ γ ∧ Disjoint t γ), modelWeight p r γ) =
      (∏ j ∈ s, r j) * (∏ j ∈ t, (1 - r j)) := by
  classical
  let a : Fin p → ℝ := fun j => if j ∈ t then 0 else r j
  let b : Fin p → ℝ := fun j => if j ∈ s then 0 else 1 - r j
  have hterm (γ : Finset (Fin p)) : (∏ j, if j ∈ γ then a j else b j) =
      if s ⊆ γ ∧ Disjoint t γ then modelWeight p r γ else 0 := by
    split
    · rename_i hγ
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j ∈ γ
      · have ht : j ∉ t := fun ht => Finset.disjoint_left.mp hγ.2 ht hj
        simp [a, b, hj, ht]
      · have hs : j ∉ s := fun hs => hj (hγ.1 hs)
        simp [a, b, hj, hs]
    · rename_i hγ
      rcases not_and_or.mp hγ with hs | ht
      · obtain ⟨j, hjs, hjγ⟩ := Finset.not_subset.mp hs
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a, b, hjs, hjγ])
      · have hex : ∃ j, j ∈ t ∧ j ∈ γ := by
          by_contra! h
          exact ht (Finset.disjoint_left.mpr fun j hj hjγ => h j hj hjγ)
        obtain ⟨j, hjt, hjγ⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [a, b, hjt, hjγ])
  have hpow : (Finset.univ : Finset (Fin p)).powerset = Finset.univ := by ext γ; simp
  have hsum : (∑ γ : Finset (Fin p), ∏ j, if j ∈ γ then a j else b j) =
      ∏ j, (a j + b j) := by
    have hp := Finset.prod_add a b Finset.univ
    rw [hpow] at hp
    calc
      (∑ γ : Finset (Fin p), ∏ j, if j ∈ γ then a j else b j) =
          ∑ γ : Finset (Fin p), (∏ j ∈ γ, a j) *
            ∏ j ∈ (Finset.univ : Finset (Fin p)) \ γ, b j := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [Finset.prod_ite]
        congr 1 <;> congr 1 <;> ext j <;> simp
      _ = _ := hp.symm
  have hab (j : Fin p) : a j + b j =
      (if j ∈ s then r j else 1) * (if j ∈ t then 1 - r j else 1) := by
    by_cases hs : j ∈ s
    · have ht : j ∉ t := fun ht => Finset.disjoint_left.mp hst hs ht
      simp [a, b, hs, ht]
    · by_cases ht : j ∈ t <;> simp [a, b, hs, ht]
  have hfilter (u : Finset (Fin p)) : Finset.univ.filter (fun j => j ∈ u) = u := by
    ext j; simp
  calc
    (∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter
      (fun γ => s ⊆ γ ∧ Disjoint t γ), modelWeight p r γ) =
        ∑ γ : Finset (Fin p), ∏ j, if j ∈ γ then a j else b j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ _ => (hterm γ).symm
    _ = ∏ j, (a j + b j) := hsum
    _ = (∏ j ∈ s, r j) * (∏ j ∈ t, (1 - r j)) := by
      simp only [hab, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
        mul_one, hfilter]

private lemma modelWeight_inclusion (p : ℕ) (r : Fin p → ℝ) (j : Fin p) :
    (∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => j ∈ γ),
      modelWeight p r γ) = r j := by
  simpa using modelWeight_event p r {j} ∅ (by simp)

private lemma expectedModelSize_eq (p : ℕ) (r : Fin p → ℝ) :
    expectedModelSize p r = ∑ j, r j := by
  classical
  have hcard (γ : Finset (Fin p)) : (γ.card : ℝ) =
      ∑ j : Fin p, if j ∈ γ then (1 : ℝ) else 0 := by
    calc
      (γ.card : ℝ) = ∑ j ∈ γ, (1 : ℝ) := by simp
      _ = _ := by rw [← Finset.sum_filter]; congr 1; ext j; simp
  simp only [expectedModelSize, hcard, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, modelWeight_inclusion]

private lemma gaussianCoefficientPrior_probability (p : ℕ) (γ : Finset (Fin p))
    (σ2 : ℝ) : IsProbabilityMeasure (gaussianCoefficientPrior p γ σ2) := by
  unfold gaussianCoefficientPrior
  have (j : Fin p) : IsProbabilityMeasure
      (if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac (0 : ℝ)) := by
    split <;> infer_instance
  infer_instance

private lemma coefficientCovariance_eq (p : ℕ) (γ : Finset (Fin p))
    (σ2 : ℝ) (hσ2 : 0 ≤ σ2) : coefficientCovariance p γ σ2 =
      σ2 • (1 : Matrix γ γ ℝ) := by
  classical
  let ν : Fin p → Measure ℝ := fun j =>
    if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac 0
  have (j : Fin p) : IsProbabilityMeasure (ν j) := by dsimp [ν]; split <;> infer_instance
  have hmap (i : γ) : (Measure.pi ν).map (fun β => β i.val) =
      gaussianReal 0 σ2.toNNReal := by
    simpa [ν, i.property] using (measurePreserving_eval ν i.val).map_eq
  have hlp (i : γ) : MemLp (fun β : Fin p → ℝ => β i.val) 2 (Measure.pi ν) := by
    have hp : MeasurePreserving (fun β : Fin p → ℝ => β i.val)
        (Measure.pi ν) (gaussianReal 0 σ2.toNNReal) := ⟨measurable_pi_apply i.val, hmap i⟩
    exact (memLp_id_gaussianReal 2).comp_measurePreserving hp
  have hdiag (i : γ) : covariance (fun β : Fin p → ℝ => β i.val)
      (fun β => β i.val) (Measure.pi ν) = σ2 := by
    calc
      covariance (fun β : Fin p → ℝ => β i.val) (fun β => β i.val) (Measure.pi ν) =
          covariance id id (gaussianReal 0 σ2.toNNReal) := by
        rw [← hmap i]
        exact (covariance_map_fun measurable_id.aestronglyMeasurable
          measurable_id.aestronglyMeasurable (measurable_pi_apply i.val).aemeasurable).symm
      _ = σ2 := by
        rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
        exact Real.coe_toNNReal σ2 hσ2
  have hind : iIndepFun (fun j : Fin p => fun β : Fin p → ℝ => β j) (Measure.pi ν) :=
    iIndepFun_pi fun _ => measurable_id.aemeasurable
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [coefficientCovariance, gaussianCoefficientPrior, ν] using hdiag i
  · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hz := (hind.indepFun hij').covariance_eq_zero (hlp i) (hlp j)
    simpa [coefficientCovariance, gaussianCoefficientPrior, ν, hij] using hz

private lemma scalar_covariance_eigenvalue (p : ℕ) (γ : Finset (Fin p)) (σ2 eig : ℝ)
    (hσ2 : 0 ≤ σ2) (v : γ → ℝ) (hv : v ≠ 0)
    (he : Matrix.mulVec (coefficientCovariance p γ σ2) v = eig • v) : eig = σ2 := by
  classical
  rw [coefficientCovariance_eq p γ σ2 hσ2, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have h := congrFun he i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact (mul_right_cancel₀ hi h).symm

private lemma variancePrior_properties (shape rate lower upper : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) :
    IsProbabilityMeasure (variancePrior shape rate lower upper) ∧
      (variancePrior shape rate lower upper) (Set.Icc lower upper) = 1 := by
  have hu : 0 < upper := hlower.trans hinterval
  have hi : upper⁻¹ < lower⁻¹ := (inv_lt_inv₀ hu hlower).mpr hinterval
  have hpdf : Measurable (gammaPDF shape rate) :=
    (measurable_gammaPDFReal shape rate).ennreal_ofReal
  have hs : {t | gammaPDF shape rate t ≠ 0} ∩ Set.Ioo upper⁻¹ lower⁻¹ =
      Set.Ioo upper⁻¹ lower⁻¹ := by
    ext t
    constructor
    · exact And.right
    · intro ht
      refine ⟨?_, ht⟩
      exact (ENNReal.ofReal_pos.mpr
        (gammaPDFReal_pos hshape hrate ((inv_pos.mpr hu).trans ht.1))).ne'
  have hmass : gammaMeasure shape rate (Set.Ioo upper⁻¹ lower⁻¹) ≠ 0 := by
    rw [gammaMeasure, ne_eq, withDensity_apply_eq_zero hpdf, hs, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hi)).ne'
  have hsub : Set.Ioo upper⁻¹ lower⁻¹ ⊆
      (fun t : ℝ => t⁻¹) ⁻¹' Set.Icc lower upper := by
    intro t ht
    have htpos : 0 < t := (inv_pos.mpr hu).trans ht.1
    constructor
    · have h := (inv_lt_inv₀ (inv_pos.mpr hlower) htpos).mpr ht.2
      simpa using h.le
    · have h := (inv_lt_inv₀ htpos (inv_pos.mpr hu)).mpr ht.1
      simpa using h.le
  have hmap : (gammaMeasure shape rate).map (fun t : ℝ => t⁻¹)
      (Set.Icc lower upper) ≠ 0 := by
    rw [Measure.map_apply measurable_inv measurableSet_Icc]
    exact ne_of_gt ((pos_iff_ne_zero.mpr hmass).trans_le (measure_mono hsub))
  have : IsProbabilityMeasure (gammaMeasure shape rate) :=
    isProbabilityMeasure_gammaMeasure hshape hrate
  have : IsProbabilityMeasure ((gammaMeasure shape rate).map (fun t : ℝ => t⁻¹)) :=
    ⟨by rw [Measure.map_apply measurable_inv MeasurableSet.univ]; simp⟩
  exact ⟨cond_isProbabilityMeasure hmap,
    cond_apply_self hmap (measure_ne_top _ _)⟩

private lemma gaussianCoefficientPrior_measurable (p : ℕ) (γ : Finset (Fin p)) :
    Measurable (gaussianCoefficientPrior p γ) := by
  have (σ2 : ℝ) := gaussianCoefficientPrior_probability p γ σ2
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  have hsm : ∀ j, MeasurableSet (s j) := by simpa using hs
  have hm (j : Fin p) : Measurable (fun σ2 : ℝ =>
      if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac (0 : ℝ)) := by
    by_cases hj : j ∈ γ
    · simp only [hj, ite_true]
      fun_prop
    · simp only [hj, ite_false]
      exact measurable_const
  simp only [gaussianCoefficientPrior, Measure.pi_pi]
  exact Finset.measurable_prod _ fun j _ => (Measure.measurable_coe (hsm j)).comp (hm j)

private lemma gaussianKernel_probability (p k : ℕ) (γ : Finset (Fin p)) (σ2 : ℝ) :
    IsProbabilityMeasure ((gaussianCovariatePrior k σ2).prod
      (gaussianCoefficientPrior p γ σ2)) := by
  have := gaussianCoefficientPrior_probability p γ σ2
  unfold gaussianCovariatePrior
  infer_instance

private lemma gaussianKernel_measurable (p k : ℕ) (γ : Finset (Fin p)) :
    Measurable (fun σ2 => (gaussianCovariatePrior k σ2).prod
      (gaussianCoefficientPrior p γ σ2)) := by
  have hgauss : Measurable (fun σ2 : ℝ => gaussianReal 0 σ2.toNNReal) := by fun_prop
  have hpi : Measurable (fun σ2 : ℝ =>
      Measure.pi fun _ : Fin k => gaussianReal 0 σ2.toNNReal) := by
    have hc := gaussianCoefficientPrior_measurable k Finset.univ
    have he : gaussianCoefficientPrior k Finset.univ = fun σ2 : ℝ =>
        Measure.pi fun _ : Fin k => gaussianReal 0 σ2.toNNReal := by
      funext σ2
      simp only [gaussianCoefficientPrior, Finset.mem_univ, ite_true]
    rw [he] at hc
    exact hc
  have hcov : Measurable (gaussianCovariatePrior k) := by
    exact ProbabilityMeasure.measurable_fun_prod.comp
      ((hgauss.subtype_mk (h := fun σ2 =>
        (inferInstance : IsProbabilityMeasure (gaussianReal 0 σ2.toNNReal)))).prodMk
        (hpi.subtype_mk (h := fun σ2 => (inferInstance : IsProbabilityMeasure
          (Measure.pi fun _ : Fin k => gaussianReal 0 σ2.toNNReal)))))
  have (σ2 : ℝ) : IsProbabilityMeasure (gaussianCovariatePrior k σ2) := by
    unfold gaussianCovariatePrior
    infer_instance
  have (σ2 : ℝ) := gaussianCoefficientPrior_probability p γ σ2
  exact ProbabilityMeasure.measurable_fun_prod.comp
    ((hcov.subtype_mk (h := fun σ2 =>
      (inferInstance : IsProbabilityMeasure (gaussianCovariatePrior k σ2)))).prodMk
      ((gaussianCoefficientPrior_measurable p γ).subtype_mk (h := fun σ2 =>
        (inferInstance : IsProbabilityMeasure (gaussianCoefficientPrior p γ σ2)))))

private lemma parameterPrior_probability (p k : ℕ) (shape rate lower upper : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) (γ : Finset (Fin p)) :
    IsProbabilityMeasure (parameterPrior p k shape rate lower upper γ) := by
  have := (variancePrior_properties shape rate lower upper hshape hrate hlower hinterval).1
  apply isProbabilityMeasure_bind (gaussianKernel_measurable p k γ).aemeasurable
  exact ae_of_all _ fun σ2 => gaussianKernel_probability p k γ σ2

private lemma gaussianKernel_coordinate_moments (p k : ℕ) (γ : Finset (Fin p))
    (σ2 : ℝ) (i : γ) :
    let ν := (gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)
    MemLp (fun θ : Parameters p k => θ.2 i.val) 2 ν ∧
    (∫ θ, θ.2 i.val ∂ν) = 0 ∧
    (∫ θ, (θ.2 i.val) ^ 2 ∂ν) = (σ2.toNNReal : ℝ) := by
  dsimp only
  have : IsProbabilityMeasure (gaussianCovariatePrior k σ2) := by
    unfold gaussianCovariatePrior; infer_instance
  have := gaussianCoefficientPrior_probability p γ σ2
  let a : Fin p → Measure ℝ := fun j =>
    if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac 0
  have (j : Fin p) : IsProbabilityMeasure (a j) := by dsimp [a]; split <;> infer_instance
  have hm : MeasurePreserving (fun θ : Parameters p k => θ.2 i.val)
      ((gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2))
      (gaussianReal 0 σ2.toNNReal) := by
    simpa [a, gaussianCoefficientPrior, i.property, Function.comp_def] using
      (measurePreserving_eval a i.val).comp
        (measurePreserving_snd (μ := gaussianCovariatePrior k σ2)
          (ν := gaussianCoefficientPrior p γ σ2))
  refine ⟨(memLp_id_gaussianReal 2).comp_measurePreserving hm, ?_, ?_⟩
  · have h := integral_id_gaussianReal (μ := 0) (v := σ2.toNNReal)
    rw [← hm.map_eq, integral_map (f := fun t : ℝ => t) hm.aemeasurable
      measurable_id.aestronglyMeasurable] at h
    exact h
  · have h : (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 σ2.toNNReal) = (σ2.toNNReal : ℝ) := by
      have hv := variance_eq_integral (μ := gaussianReal 0 σ2.toNNReal)
        (X := id) measurable_id.aemeasurable
      simpa only [variance_id_gaussianReal, integral_id_gaussianReal, id_eq, sub_zero] using hv.symm
    rw [← hm.map_eq, integral_map hm.aemeasurable (by fun_prop)] at h
    exact h

private lemma parameterPrior_integral (p k : ℕ) (shape rate lower upper : ℝ)
    (γ : Finset (Fin p)) (f : Parameters p k → ℝ)
    (hf : Integrable f (parameterPrior p k shape rate lower upper γ)) :
    (∫ θ, f θ ∂parameterPrior p k shape rate lower upper γ) =
      ∫ σ2, ∫ θ, f θ ∂(gaussianCovariatePrior k σ2).prod
        (gaussianCoefficientPrior p γ σ2) ∂variancePrior shape rate lower upper := by
  let κ : Kernel ℝ (Parameters p k) := ⟨_, gaussianKernel_measurable p k γ⟩
  have : IsMarkovKernel κ := ⟨fun σ2 => gaussianKernel_probability p k γ σ2⟩
  have : IsZeroOrProbabilityMeasure (variancePrior shape rate lower upper) := by
    unfold variancePrior; infer_instance
  change Integrable f (κ ∘ₘ variancePrior shape rate lower upper) at hf
  change (∫ θ, f θ ∂(κ ∘ₘ variancePrior shape rate lower upper)) = _
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  simp only [Kernel.const_apply]
  rfl

private lemma parameterPrior_coordinate_memLp (p k : ℕ) (shape rate lower upper : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) (γ : Finset (Fin p)) (i : γ) :
    MemLp (fun θ : Parameters p k => θ.2 i.val) 2
      (parameterPrior p k shape rate lower upper γ) := by
  have := (variancePrior_properties shape rate lower upper hshape hrate hlower hinterval).1
  let κ : Kernel ℝ (Parameters p k) := ⟨_, gaussianKernel_measurable p k γ⟩
  have : IsMarkovKernel κ := ⟨fun σ2 => gaussianKernel_probability p k γ σ2⟩
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  change Integrable (fun θ : Parameters p k => (θ.2 i.val) ^ 2)
    (κ ∘ₘ variancePrior shape rate lower upper)
  apply (Measure.integrable_comp_iff (by fun_prop)).mpr
  constructor
  · exact ae_of_all _ fun σ2 => by
      have h := (gaussianKernel_coordinate_moments p k γ σ2 i).1
      change Integrable (fun θ : Parameters p k => (θ.2 i.val) ^ 2)
        ((gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2))
      have hi := h.integrable_mul h
      change Integrable (fun θ : Parameters p k => θ.2 i.val * θ.2 i.val)
        ((gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)) at hi
      simpa only [pow_two] using hi
  · have he (σ2 : ℝ) : (∫ θ : Parameters p k, ‖(θ.2 i.val) ^ 2‖ ∂κ σ2) =
        (σ2.toNNReal : ℝ) := by
      change (∫ θ : Parameters p k, ‖(θ.2 i.val) ^ 2‖
        ∂(gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)) = _
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using
        (gaussianKernel_coordinate_moments p k γ σ2 i).2.2
    simp only [he]
    refine (integrable_const upper).mono' (by fun_prop) ?_
    filter_upwards [ae_cond_mem (μ := (gammaMeasure shape rate).map (fun t : ℝ => t⁻¹))
      measurableSet_Icc] with σ2 hσ2
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
      Real.coe_toNNReal σ2 (hlower.le.trans hσ2.1)]
    exact hσ2.2

private lemma marginalCoefficientCovariance_eq (p k : ℕ) (shape rate lower upper : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) (γ : Finset (Fin p)) :
    marginalCoefficientCovariance p k shape rate lower upper γ =
      (∫ σ2, σ2 ∂variancePrior shape rate lower upper) • (1 : Matrix γ γ ℝ) := by
  classical
  have := parameterPrior_probability p k shape rate lower upper
    hshape hrate hlower hinterval γ
  have hlp (i : γ) := parameterPrior_coordinate_memLp p k shape rate lower upper
    hshape hrate hlower hinterval γ i
  have hmean (i : γ) : (∫ θ, θ.2 i.val
      ∂parameterPrior p k shape rate lower upper γ) = 0 := by
    rw [parameterPrior_integral p k shape rate lower upper γ _
      ((hlp i).integrable (by simp))]
    have hm (σ2 : ℝ) := (gaussianKernel_coordinate_moments p k γ σ2 i).2.1
    simp only [hm, integral_zero]
  have hcov (σ2 : ℝ) (i j : γ) :
      covariance (fun θ : Parameters p k => θ.2 i.val) (fun θ => θ.2 j.val)
        ((gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)) =
      coefficientCovariance p γ σ2 i j := by
    have : IsProbabilityMeasure (gaussianCovariatePrior k σ2) := by
      unfold gaussianCovariatePrior; infer_instance
    have := gaussianCoefficientPrior_probability p γ σ2
    have hm : MeasurePreserving Prod.snd
        ((gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2))
        (gaussianCoefficientPrior p γ σ2) := measurePreserving_snd
    have h := covariance_map_fun (μ := (gaussianCovariatePrior k σ2).prod
        (gaussianCoefficientPrior p γ σ2)) (X := fun β : Fin p → ℝ => β i.val)
      (Y := fun β : Fin p → ℝ => β j.val) (Z := Prod.snd)
      (measurable_pi_apply i.val).aestronglyMeasurable
      (measurable_pi_apply j.val).aestronglyMeasurable measurable_snd.aemeasurable
    rw [hm.map_eq] at h
    exact h.symm
  have hproduct (σ2 : ℝ) (i j : γ) : (∫ θ : Parameters p k, θ.2 i.val * θ.2 j.val
      ∂(gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)) =
      coefficientCovariance p γ σ2 i j := by
    have hm₁ := gaussianKernel_coordinate_moments p k γ σ2 i
    have hm₂ := gaussianKernel_coordinate_moments p k γ σ2 j
    have := gaussianKernel_probability p k γ σ2
    have h := hcov σ2 i j
    rw [covariance_eq_sub hm₁.1 hm₂.1, hm₁.2.1, hm₂.2.1, zero_mul, sub_zero] at h
    exact h
  ext i j
  change covariance (fun θ : Parameters p k => θ.2 i.val) (fun θ => θ.2 j.val)
    (parameterPrior p k shape rate lower upper γ) =
    (∫ σ2, σ2 ∂variancePrior shape rate lower upper) * (if i = j then 1 else 0)
  rw [covariance_eq_sub (hlp i) (hlp j), hmean i, hmean j,
    zero_mul, sub_zero, parameterPrior_integral p k shape rate lower upper γ _
      ((hlp i).integrable_mul (hlp j))]
  change (∫ σ2, ∫ θ : Parameters p k, θ.2 i.val * θ.2 j.val
      ∂(gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)
      ∂variancePrior shape rate lower upper) = _
  simp_rw [hproduct]
  have hae : (fun σ2 => coefficientCovariance p γ σ2 i j) =ᵐ[
      variancePrior shape rate lower upper] (fun σ2 => σ2 * (if i = j then 1 else 0)) := by
    filter_upwards [ae_cond_mem (μ := (gammaMeasure shape rate).map (fun t : ℝ => t⁻¹))
      measurableSet_Icc] with σ2 hσ2
    rw [coefficientCovariance_eq p γ σ2 (hlower.le.trans hσ2.1)]
    change σ2 * (if i = j then 1 else 0) = _
    rfl
  rw [integral_congr_ae hae, integral_mul_const]

private lemma varianceMean_bounds (shape rate lower upper : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) :
    (∫ σ2, σ2 ∂variancePrior shape rate lower upper) ∈ Set.Icc lower upper := by
  have := (variancePrior_properties shape rate lower upper hshape hrate hlower hinterval).1
  have hae : ∀ᵐ σ2 ∂variancePrior shape rate lower upper, σ2 ∈ Set.Icc lower upper :=
    ae_cond_mem measurableSet_Icc
  have hi : Integrable (fun σ2 : ℝ => σ2) (variancePrior shape rate lower upper) := by
    refine (integrable_const upper).mono' measurable_id.aestronglyMeasurable ?_
    filter_upwards [hae] with σ2 hσ2
    rw [Real.norm_eq_abs, abs_of_nonneg (hlower.le.trans hσ2.1)]
    exact hσ2.2
  constructor
  · simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae (integrable_const lower) hi (hae.mono fun _ h => h.1)
  · simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae hi (integrable_const upper) (hae.mono fun _ h => h.2)

/-- **Global Bayes factor for rare-variant association.** For the independent-observation
logistic model with minor-allele counts in `{0,1,2}`, arbitrary proper parameter priors,
and a conditional prior `w` on nonempty variant subsets, the alternative is their mixture.
Its evidence divided by the empty-model evidence equals the
conditional-prior-weighted sum of individual model Bayes factors. Likelihood weighting the
joint hypothesis prior gives posterior alternative probability
`(1 - π₀) BF / (π₀ + (1 - π₀) BF)`.

The source-specific `parameterPrior` draws one shared latent variance from an inverse-gamma
law truncated to `[lower, upper]`, with `0 < lower < upper`. Given this variance, included
variant coefficients are independent centered Gaussians and excluded coefficients are zero.
The Gaussian covariate block includes the intercept as the constant covariate and uses the
same shared variance, implementing the source's equal α/β variance convention. Independence
is conditional on the shared variance; marginal independence is not asserted. Conditional
variant covariance is `σ2 • 1`, so each eigenvalue witnessed by a nonzero eigenvector equals
`σ2` and lies in the truncation interval. Marginal covariance eigenvalues also stay in this
interval after integrating out the shared variance.

Independent inclusion probabilities are antitone in minor allele frequency, favoring rare
variants. Their sum is the expected unconditioned model size. Controlling model-size growth
is a prior-design rationale requiring further conditions, rather than an asymptotic bound
asserted here.

Positive shape and rate, a positive nondegenerate truncation interval, nonzero alternative
prior mass, proper parameter priors, and `π₀ ∈ [0,1]` make the construction probabilistically
meaningful. Positivity of both evidences and of the posterior denominator is included.
The source-specific Bayes-factor and posterior identities specialize the generic identities
to `μ γ = parameterPrior p k shape rate lower upper γ` and `w γ = alternativeWeight p r γ`.

Source: F. Liang and M. Xiong, *Bayesian detection of causal rare variants under posterior
consistency*, PLoS ONE 8(7):e69633 (2013), equations 1–4 and Methods (priors, Bayes factor
estimation, rare variant detection), https://doi.org/10.1371/journal.pone.0069633. -/
public theorem globalBayesFactor_eq_mixture_and_posterior
    (p n k : ℕ) (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ)
    (y : Fin n → Bool) (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwnull : w ∅ = 0) (hwsum : ∑ γ, w γ = 1)
    (shape rate lower upper π₀ : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1)
    (maf : (q : ℕ) → Fin q → ℝ) (inclusion : ℕ → ℝ → ℝ)
    (hmaf : ∀ q j, maf q j ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hinclusion : ∀ q t, t ∈ Set.Icc (0 : ℝ) (1 / 2) →
      inclusion q t ∈ Set.Icc (0 : ℝ) 1)
    (hrare : ∀ q, AntitoneOn (inclusion q) (Set.Icc (0 : ℝ) (1 / 2)))
    (hH₁ : 0 < 1 - modelWeight p (fun j => inclusion p (maf p j)) ∅) :
    let r := fun j => inclusion p (maf p j)
    let m₀ := modelEvidence p n k x z y μ ∅
    let m₁ := alternativeEvidence p n k x z y w μ
    let BF := m₁ / m₀
    0 < m₀ ∧ 0 < m₁ ∧ 0 < π₀ * m₀ + (1 - π₀) * m₁ ∧
    BF = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => γ ≠ ∅),
      w γ * (modelEvidence p n k x z y μ γ / m₀) ∧
    alternativePosterior p n k x z y w μ π₀ =
      (1 - π₀) * BF / (π₀ + (1 - π₀) * BF) ∧
    (∀ γ, IsProbabilityMeasure (parameterPrior p k shape rate lower upper γ)) ∧
    (∀ γ, 0 ≤ alternativeWeight p r γ) ∧ (∑ γ, alternativeWeight p r γ = 1) ∧
    (variancePrior shape rate lower upper) (Set.Icc lower upper) = 1 ∧
    (∀ (γ : Finset (Fin p)) (σ2 : ℝ), σ2 ∈ Set.Icc lower upper →
      coefficientCovariance p γ σ2 = σ2 • (1 : Matrix γ γ ℝ) ∧
      ∀ (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
        Matrix.mulVec (coefficientCovariance p γ σ2) v = eig • v →
        eig = σ2 ∧ eig ∈ Set.Icc lower upper) ∧
    (∀ (γ : Finset (Fin p)) (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
      Matrix.mulVec (marginalCoefficientCovariance p k shape rate lower upper γ) v =
        eig • v → eig ∈ Set.Icc lower upper) ∧
    (∀ q, ∑ γ : Finset (Fin q),
      modelWeight q (fun j => inclusion q (maf q j)) γ = 1) ∧
    (∀ q (s t : Finset (Fin q)), Disjoint s t →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter
          (fun γ => s ⊆ γ ∧ Disjoint t γ),
        modelWeight q (fun j => inclusion q (maf q j)) γ) =
      (∏ j ∈ s, inclusion q (maf q j)) * (∏ j ∈ t, (1 - inclusion q (maf q j)))) ∧
    (∀ q (i j : Fin q), maf q i ≤ maf q j →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => j ∈ γ),
        modelWeight q (fun l => inclusion q (maf q l)) γ) ≤
      ∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => i ∈ γ),
        modelWeight q (fun l => inclusion q (maf q l)) γ) ∧
    (∀ q, expectedModelSize q (fun j => inclusion q (maf q j)) =
      ∑ j, inclusion q (maf q j)) ∧
    (let μrare := parameterPrior p k shape rate lower upper
     let wrare := alternativeWeight p r
     let mrare₀ := modelEvidence p n k x z y μrare ∅
     let mrare₁ := alternativeEvidence p n k x z y wrare μrare
     let BFrare := mrare₁ / mrare₀
     BFrare = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => γ ≠ ∅),
       wrare γ * (modelEvidence p n k x z y μrare γ / mrare₀) ∧
     alternativePosterior p n k x z y wrare μrare π₀ =
       (1 - π₀) * BFrare / (π₀ + (1 - π₀) * BFrare)) := by
  dsimp only
  have hr (q : ℕ) (j : Fin q) : inclusion q (maf q j) ∈ Set.Icc (0 : ℝ) 1 :=
    hinclusion q (maf q j) (hmaf q j)
  have hparams : ∀ γ, IsProbabilityMeasure (parameterPrior p k shape rate lower upper γ) :=
    parameterPrior_probability p k shape rate lower upper hshape hrate hlower hinterval
  have hwrare : ∀ γ, 0 ≤ alternativeWeight p (fun j => inclusion p (maf p j)) γ :=
    alternativeWeight_nonneg p _ (hr p) hH₁
  have hwsumrare := alternativeWeight_sum p (fun j => inclusion p (maf p j)) hH₁
  have hvariance := variancePrior_properties shape rate lower upper
    hshape hrate hlower hinterval
  have hm₀ := modelEvidence_pos p n k x z y μ hμ ∅
  have hm₁ := alternativeEvidence_pos p n k x z y μ hμ w hw hwsum
  refine ⟨hm₀, hm₁, denominator_pos _ _ π₀ hm₀ hm₁ hπ₀,
    bayesFactor_mixture p n k x z y μ hμ w hw hwnull,
    posterior_bayesFactor p n k x z y μ hμ w hw hwsum π₀ hπ₀,
    hparams, hwrare, hwsumrare, hvariance.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ σ2 hσ2
    have hσ2pos : 0 ≤ σ2 := hlower.le.trans hσ2.1
    refine ⟨coefficientCovariance_eq p γ σ2 hσ2pos, ?_⟩
    intro eig v hv he
    have heig := scalar_covariance_eigenvalue p γ σ2 eig hσ2pos v hv he
    exact ⟨heig, by simpa [heig] using hσ2⟩
  · intro γ eig v hv he
    rw [marginalCoefficientCovariance_eq p k shape rate lower upper
      hshape hrate hlower hinterval γ, Matrix.smul_mulVec, Matrix.one_mulVec] at he
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    have h := congrFun he i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have heig := (mul_right_cancel₀ hi h).symm
    simpa [heig] using varianceMean_bounds shape rate lower upper
      hshape hrate hlower hinterval
  · exact fun q => modelWeight_sum q _
  · exact fun q s t hst => modelWeight_event q _ s t hst
  · intro q i j hij
    rw [modelWeight_inclusion, modelWeight_inclusion]
    exact hrare q (hmaf q i) (hmaf q j) hij
  · exact fun q => expectedModelSize_eq q _
  · exact ⟨bayesFactor_mixture p n k x z y _ hparams _ hwrare
      (by simp [alternativeWeight]),
      posterior_bayesFactor p n k x z y _ hparams _ hwrare hwsumrare π₀ hπ₀⟩

end WantedExt.Biology.RareVariantGlobalBayesFactorWanted
