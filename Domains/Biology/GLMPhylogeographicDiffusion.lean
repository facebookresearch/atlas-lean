/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.SubstitutionModels
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

/-!
# GLM parameterization of discrete phylogeographic diffusion

A discrete trait on finitely many locations evolves as a continuous-time Markov chain whose
relative rates follow a generalized linear model: off the diagonal the rate from `i` to `j` is
the exponential of a linear predictor in the covariates `x i j p`, and the diagonal holds minus
the off-diagonal row sum. Inclusion indicators select predictors under independent Bernoulli
priors, and the inclusion Bayes factor compares posterior to prior inclusion odds.

## Main definitions

* `WantedExt.Biology.GLMPhylogeographicDiffusionWanted.glmRelativeRate`: the relative GLM
  generator built from `gtrRate` with constant frequencies.
* `WantedExt.Biology.GLMPhylogeographicDiffusionWanted.unitIncrease`: increase of one
  predictor for one ordered pair by one.
* `WantedExt.Biology.GLMPhylogeographicDiffusionWanted.inclusionBayesFactor`: the inclusion
  likelihood ratio of an observed event under inclusion and exclusion.

## Main results

* `WantedExt.Biology.GLMPhylogeographicDiffusionWanted.glm_parameterization_properties`: for
  `μ > 0` the scaled generator is a rate matrix with strictly positive jump rates and zero row
  sums, and a unit increase of an included predictor scales the jump rate of that ordered pair
  `i ≠ j` by `exp (β p)`; under measurable inclusion indicators with independent
  Bernoulli(`q`) laws, `0 < q < 1`, a measurable observed event of positive probability, and
  positive posterior exclusion probability, the inclusion likelihood ratio equals posterior
  inclusion odds divided by `q / (1 - q)`.

## References

* M. A. Suchard et al., "Bayesian phylogenetic and phylodynamic data integration using
  BEAST 1.10", Virus Evolution 4 (2018), vey016, Section 2 (discrete trait models),
  https://doi.org/10.1093/ve/vey016.
* P. Lemey et al., "Unifying viral genetics and human transportation data to predict the
  global transmission dynamics of human influenza H3N2", PLoS Pathogens 10 (2014), e1003932,
  https://doi.org/10.1371/journal.ppat.1003932.
-/

@[expose] public section

namespace WantedExt.Biology.GLMPhylogeographicDiffusionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.SubstitutionModels
open scoped BigOperators

/-- The relative GLM generator: exponential linear predictors off the diagonal and
minus their row sum on the diagonal. `true` represents inclusion and `false` exclusion.
The constant frequencies in `gtrRate` are an algebraic construction; predictors are
indexed by ordered pairs and need not be symmetric. -/
noncomputable def glmRelativeRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) : Matrix ι ι ℝ :=
  gtrRate (fun _ => 1) (fun i j =>
    Real.exp (∑ p, (if δ p then (1 : ℝ) else 0) * β p * x i j p))

/-- The relative GLM generator is a rate matrix for all coefficients and inclusions. -/
theorem isRateMatrix_glmRelativeRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) :
    IsRateMatrix (glmRelativeRate β δ x) := by
  apply isRateMatrix_gtrRate
  · intro i
    exact zero_le_one
  · intro i j hij
    exact (Real.exp_pos _).le

/-- Increase just the predictor `p` for the ordered pair `(i, j)` by one. -/
def unitIncrease {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (x : ι → ι → κ → ℝ) (i j : ι) (p : κ) : ι → ι → κ → ℝ :=
  fun a b k => if a = i ∧ b = j ∧ k = p then x a b k + 1 else x a b k

/-- Inclusion Bayes factor, as the likelihood ratio of the observed event `D`
under the prior conditioned on inclusion and exclusion. -/
noncomputable def inclusionBayesFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (δ : Ω → Bool) (D : Set Ω) : ℝ :=
  (cond P {ω | δ ω = true}).real D / (cond P {ω | δ ω = false}).real D

/-- Off-diagonal entries of `glmRelativeRate` are the exponential predictors. -/
private theorem glmRelativeRate_offDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) {i j : ι}
    (hij : i ≠ j) :
    glmRelativeRate β δ x i j
      = Real.exp (∑ p, (if δ p then (1 : ℝ) else 0) * β p * x i j p) := by
  simp [glmRelativeRate, gtrRate, hij]

/-- Off-diagonal entries of the scaled generator `μ • glmRelativeRate β δ x`. -/
private theorem smul_glm_offDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : ℝ) (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) {i j : ι}
    (hij : i ≠ j) :
    (μ • glmRelativeRate β δ x) i j
      = μ * Real.exp (∑ p, (if δ p then (1 : ℝ) else 0) * β p * x i j p) := by
  rw [Matrix.smul_apply, smul_eq_mul, glmRelativeRate_offDiag β δ x hij]

/-- Rows of the scaled generator `μ • glmRelativeRate β δ x` sum to zero. -/
private theorem sum_smul_glm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (μ : ℝ) (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ) (i : ι) :
    ∑ j, (μ • glmRelativeRate β δ x) i j = 0 := by
  have h0 : ∑ j, gtrRate (fun _ => 1)
      (fun a b => Real.exp (∑ p, (if δ p then (1 : ℝ) else 0) * β p * x a b p))
      i j = 0 :=
    sum_gtrRate _ _ _
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, glmRelativeRate]
  rw [h0, mul_zero]

/-- A unit increase of an included predictor adds `β p` to the log rate of `(i, j)`. -/
private theorem sum_unitIncrease {ι κ : Type*} [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (β : κ → ℝ) (δ : κ → Bool) (x : ι → ι → κ → ℝ)
    (i j : ι) (p : κ) (hδp : δ p = true) :
    ∑ k, (if δ k then (1 : ℝ) else 0) * β k * unitIncrease x i j p i j k
      = (∑ k, (if δ k then (1 : ℝ) else 0) * β k * x i j k) + β p := by
  have hx : ∀ k, k ≠ p → unitIncrease x i j p i j k = x i j k := by
    intro k hkp
    simp only [unitIncrease]
    split_ifs with h
    · exact absurd h.2.2 hkp
    · rfl
  have hp : unitIncrease x i j p i j p = x i j p + 1 := by
    simp only [unitIncrease]
    split_ifs with h
    · rfl
    · exact absurd (by simp) h
  have hif : (if δ p then (1 : ℝ) else 0) = 1 := by simp [hδp]
  have hpterm : (if δ p then (1 : ℝ) else 0) * β p * unitIncrease x i j p i j p
      = (if δ p then (1 : ℝ) else 0) * β p * x i j p + β p := by
    rw [hp, hif]; ring
  have hcongr : ∀ k ∈ Finset.univ.erase p,
      (if δ k then (1 : ℝ) else 0) * β k * unitIncrease x i j p i j k
        = (if δ k then (1 : ℝ) else 0) * β k * x i j k := by
    intro k hk
    rw [hx k (Finset.ne_of_mem_erase hk)]
  rw [← Finset.add_sum_erase (s := Finset.univ)
      (f := fun k => (if δ k then (1 : ℝ) else 0) * β k * unitIncrease x i j p i j k)
      (Finset.mem_univ p),
    ← Finset.add_sum_erase (s := Finset.univ)
      (f := fun k => (if δ k then (1 : ℝ) else 0) * β k * x i j k)
      (Finset.mem_univ p),
    Finset.sum_congr rfl hcongr, hpterm]
  ring

/-- Real-valued conditional probability as a scaled intersection measure. -/
private theorem cond_real_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s t : Set Ω} (hs : MeasurableSet s) :
    (cond P s).real t = (P s).toReal⁻¹ * (P (s ∩ t)).toReal := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Under a Bernoulli law, the inclusion event has real measure `q`. -/
private theorem real_true_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {κ : Type*} (δ : κ → Ω → Bool) (q : unitInterval) (p : κ)
    (hlaw : HasLaw (δ p) (bernoulliMeasure true false q) P) :
    P.real {ω | δ p ω = true} = (q : ℝ) := by
  have hT : MeasurableSet {x : Bool | x = true} := measurableSet_singleton true
  have h := hlaw.measureReal_eq (p := fun x : Bool => x = true) hT
  have hval : (bernoulliMeasure true false q).real {x : Bool | x = true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q hT rfl (by simp)
  exact h.trans hval

/-- Under a Bernoulli law, the exclusion event has real measure `1 - q`. -/
private theorem real_false_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {κ : Type*} (δ : κ → Ω → Bool) (q : unitInterval) (p : κ)
    (hlaw : HasLaw (δ p) (bernoulliMeasure true false q) P) :
    P.real {ω | δ p ω = false} = 1 - (q : ℝ) := by
  have hF : MeasurableSet {x : Bool | x = false} := measurableSet_singleton false
  have h := hlaw.measureReal_eq (p := fun x : Bool => x = false) hF
  have hval : (bernoulliMeasure true false q).real {x : Bool | x = false}
      = 1 - (q : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem q hF (by simp) rfl
  exact h.trans hval

set_option linter.unusedVariables false in
/-- GLM parameterization of discrete phylogeographic diffusion on finite locations
with finitely many real predictors. For every coefficient vector and binary inclusion
vector, `Q = μ • glmRelativeRate β δ x`, with `μ > 0`, has strictly positive jump rates
and zero row sums. Increasing one included predictor by one multiplies its jump rate
by `exp (β p)`.

The random inclusion indicators have independent Bernoulli laws with parameter `q`.
For observed data represented by a measurable event `D` of positive probability, the
inclusion likelihood ratio equals posterior inclusion odds divided by `q / (1 - q)`.
Measurability is the standard random-variable condition. The additional conditions
`0 < q < 1` and positive posterior exclusion probability specify the domain of finite
odds; zero posterior inclusion probability is allowed. This event formulation covers
positive-probability observations; it does not define conditioning on null events.

Sources: M. A. Suchard et al., "Bayesian phylogenetic and phylodynamic data integration
using BEAST 1.10", Virus Evolution 4 (2018), vey016, Section 2 (discrete trait models),
https://doi.org/10.1093/ve/vey016; P. Lemey et al., "Unifying viral genetics and human
transportation data to predict the global transmission dynamics of human influenza
H3N2", PLoS Pathogens 10 (2014), e1003932, https://doi.org/10.1371/journal.ppat.1003932. -/
public theorem glm_parameterization_properties {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : ℝ) (hμ : 0 < μ) (β : κ → ℝ) (x : ι → ι → κ → ℝ) :
    (∀ δ : κ → Bool,
      IsRateMatrix (μ • glmRelativeRate β δ x) ∧
      (∀ i j, i ≠ j → 0 < (μ • glmRelativeRate β δ x) i j) ∧
      (∀ i, ∑ j, (μ • glmRelativeRate β δ x) i j = 0)) ∧
    (∀ (δ : κ → Bool) (i j : ι) (p : κ), i ≠ j → δ p = true →
      (μ • glmRelativeRate β δ (unitIncrease x i j p)) i j =
        Real.exp (β p) * (μ • glmRelativeRate β δ x) i j) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (δ : κ → Ω → Bool) (q : unitInterval) (D : Set Ω)
      (hδ : ∀ p, Measurable (δ p)) (hindep : iIndepFun δ P)
      (hlaw : ∀ p, HasLaw (δ p) (bernoulliMeasure true false q) P)
      (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1)
      (hD : MeasurableSet D) (hDpos : P D ≠ 0),
      ∀ p, 0 < (cond P D).real {ω | δ p ω = false} →
        inclusionBayesFactor P (δ p) D =
          ((cond P D).real {ω | δ p ω = true} /
            (cond P D).real {ω | δ p ω = false}) / ((q : ℝ) / (1 - (q : ℝ))))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      rw [smul_glm_offDiag μ β δ x hij]
      exact mul_nonneg hμ.le (Real.exp_pos _).le
    · intro i
      exact sum_smul_glm μ β δ x i
    · intro i j hij
      rw [smul_glm_offDiag μ β δ x hij]
      exact mul_pos hμ (Real.exp_pos _)
    · intro i
      exact sum_smul_glm μ β δ x i
  · intro δ i j p hij hδp
    rw [smul_glm_offDiag μ β δ (unitIncrease x i j p) hij,
      smul_glm_offDiag μ β δ x hij, sum_unitIncrease β δ x i j p hδp, Real.exp_add]
    ring
  · intro Ω _ P _ δ q D hδ hindep hlaw hq₀ hq₁ hD hDpos p hpos
    have hT : MeasurableSet {ω | δ p ω = true} := (hδ p) (measurableSet_singleton true)
    have hF : MeasurableSet {ω | δ p ω = false} := (hδ p) (measurableSet_singleton false)
    have hPT : P.real {ω | δ p ω = true} = (q : ℝ) :=
      real_true_of_hasLaw P δ q p (hlaw p)
    have hPF : P.real {ω | δ p ω = false} = 1 - (q : ℝ) :=
      real_false_of_hasLaw P δ q p (hlaw p)
    have h1 := cond_real_eq P hT (t := D)
    have h2 := cond_real_eq P hF (t := D)
    have h3 := cond_real_eq P hD (t := {ω | δ p ω = true})
    have h4 := cond_real_eq P hD (t := {ω | δ p ω = false})
    rw [h4] at hpos
    have hmul := mul_ne_zero_iff.mp (ne_of_gt hpos)
    have hd : (P D).toReal ≠ 0 := by simpa [inv_eq_zero] using hmul.1
    have hb : (P (D ∩ {ω | δ p ω = false})).toReal ≠ 0 := hmul.2
    have hPT' : (P {ω | δ p ω = true}).toReal = (q : ℝ) := by
      rw [← measureReal_def]; exact hPT
    have hPF' : (P {ω | δ p ω = false}).toReal = 1 - (q : ℝ) := by
      rw [← measureReal_def]; exact hPF
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq₀
    have hq1 : (1 : ℝ) - (q : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hq₁)
    simp only [inclusionBayesFactor, h1, h2, h3, h4,
      Set.inter_comm {ω | δ p ω = true} D, Set.inter_comm {ω | δ p ω = false} D,
      hPT', hPF']
    field_simp

end WantedExt.Biology.GLMPhylogeographicDiffusionWanted
