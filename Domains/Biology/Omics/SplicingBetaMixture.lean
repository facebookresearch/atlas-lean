/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Data.Nat.Choose.Basic
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Mixture of betas for population splicing levels

For a splicing event in one tissue, the inclusion level `Ψ` is the fraction of an individual's
transcripts that include the exon. Jacobs et al. model its population distribution by a mixture
of three beta laws. Given an inclusion level `ψ`, the number of reads supporting the event is
binomial with success probability `ψ` and trial count equal to the combined junction reads for
the event and its cognate.

## Conventions

* The measure is on `ℝ`, with its density zero outside `(0, 1)`. The source's three components
  are indexed by `Fin 3`. Weights are nonnegative reals; normalization and positivity of the
  shape parameters are hypotheses of the probability result rather than fields of the definition.
  The parameters are supplied directly; the fitting procedure is not part of the model here.
* Exon frequency at `ψ₀` is a proportion, not a percentage. We use the inclusive tail
  `{ψ | ψ₀ ≤ ψ}`, as in the Results text. The strict tail from the Figure 1A caption has the
  same mass because a density with respect to Lebesgue measure gives a singleton zero mass.
  The threshold is an input; the paper typically uses `ψ₀ = 0.05`.
* The read-count result averages the binomial mass from equation (2) over the prior. It fixes
  the total junction count `n`, so there is no model for the distribution of read depth.

## Main definition

* `betaMixture`: the weighted sum of the three beta measures (equation (4)).

## Main results

* `isProbabilityMeasure_betaMixture`: the law is normalized under the parameter constraints.
* `betaMixture_eq_withDensity`: the mixture density is the weighted sum of the beta densities
  (equation (5)).
* `betaMixture_eq_sum_erase` and `betaMixture_single`: zero weights remove components.
* `exonFrequency_eq_sum`: the exon frequency is a weighted sum of beta tail masses.
* `integral_binomial_betaMixture`: the marginal read-count mass is a mixture of beta-binomial
  masses.

## References

* H. N. Jacobs, B. L. Gorissen, J. Guez, M. Kanai, K. Gupta, H. K. Finucane, K. J. Karczewski and
  C. B. Burge, "Widespread naturally variable human exons aid genetic interpretation",
  Nature Communications 16 (2025), Methods ("Generating estimates of Ψ values of NVEs" and
  "Mixture of Betas binomial model"), equations (2)–(5), and Results (Figure 1A),
  <https://doi.org/10.1038/s41467-025-65476-7>, PMCID PMC12727881.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Domains.Biology.Omics.SplicingBetaMixture

/-- The population inclusion measure for one splicing event in one tissue (Jacobs et al.,
equation (4)): component `i` is the beta measure with shapes `α i` and `β i`, weighted by `γ i`.
For positive shapes and weights summing to one, this is a probability measure. -/
noncomputable def betaMixture (γ : Fin 3 → ℝ≥0) (α β : Fin 3 → ℝ) : Measure ℝ :=
  ∑ i, γ i • betaMeasure (α i) (β i)

/-- The population inclusion measure is a probability measure when all shape parameters are
positive and the weights sum to one. -/
theorem isProbabilityMeasure_betaMixture {γ : Fin 3 → ℝ≥0} {α β : Fin 3 → ℝ}
    (hγ : ∑ i, γ i = 1) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    IsProbabilityMeasure (betaMixture γ α β) := by
  let (i : Fin 3) : IsProbabilityMeasure (betaMeasure (α i) (β i)) :=
    isProbabilityMeasureBeta (hα i) (hβ i)
  constructor
  simp only [betaMixture, sum_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
  exact_mod_cast hγ

/-- The density of the population inclusion measure with respect to Lebesgue measure is the
weighted sum of the three beta densities (Jacobs et al., equation (5)). -/
theorem betaMixture_eq_withDensity (γ : Fin 3 → ℝ≥0) (α β : Fin 3 → ℝ) :
    betaMixture γ α β =
      volume.withDensity (fun ψ => ∑ i, (γ i : ℝ≥0∞) * betaPDF (α i) (β i) ψ) := by
  have hm (i : Fin 3) : Measurable (betaPDF (α i) (β i)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hm' (i : Fin 3) : Measurable (fun ψ => (γ i : ℝ≥0∞) * betaPDF (α i) (β i) ψ) :=
    measurable_const.mul (hm i)
  ext s hs
  rw [withDensity_apply _ hs, lintegral_finsetSum _ (fun i _ => hm' i)]
  simp_rw [betaMixture, sum_apply, Measure.coe_nnreal_smul_apply, betaMeasure,
    withDensity_apply _ hs, lintegral_const_mul _ (hm _)]

/-- A zero weight removes that component, leaving the sum over the other two indices. -/
theorem betaMixture_eq_sum_erase {γ : Fin 3 → ℝ≥0} (α β : Fin 3 → ℝ) {j : Fin 3}
    (hj : γ j = 0) :
    betaMixture γ α β = ∑ i ∈ Finset.univ.erase j, γ i • betaMeasure (α i) (β i) := by
  rw [betaMixture, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hj, zero_smul, add_zero]

/-- If all the weight is on component `j`, the mixture is that component's beta measure. -/
theorem betaMixture_single (j : Fin 3) (α β : Fin 3 → ℝ) :
    betaMixture (Pi.single j 1) α β = betaMeasure (α j) (β j) := by
  unfold betaMixture
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]

/-- The exon frequency at `ψ₀`, the population proportion with inclusion at least `ψ₀`
when the weights sum to one, is the weighted sum of the three beta tail masses. The mass
identity holds for any nonnegative weights and positive shapes. -/
theorem exonFrequency_eq_sum {α β : Fin 3 → ℝ} (γ : Fin 3 → ℝ≥0) (ψ₀ : ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    (betaMixture γ α β).real (Set.Ici ψ₀) =
      ∑ i, (γ i : ℝ) * (betaMeasure (α i) (β i)).real (Set.Ici ψ₀) := by
  let (i : Fin 3) : IsProbabilityMeasure (betaMeasure (α i) (β i)) :=
    isProbabilityMeasureBeta (hα i) (hβ i)
  simp only [measureReal_def, betaMixture, sum_apply, Measure.coe_nnreal_smul_apply]
  rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The average of the binomial mass for `k` event reads out of `n` total event and cognate
junction reads (Jacobs et al., equation (2)) is the weighted sum of the component beta-binomial
masses. For weights summing to one, this is the marginal probability of `k` event reads. -/
theorem integral_binomial_betaMixture {α β : Fin 3 → ℝ} (γ : Fin 3 → ℝ≥0) (n k : ℕ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    (∫ ψ, (n.choose k : ℝ) * (ψ ^ k * (1 - ψ) ^ (n - k)) ∂(betaMixture γ α β)) =
      ∑ i, (γ i : ℝ) * (n.choose k : ℝ) *
        beta (α i + k) (β i + (n - k : ℕ)) / beta (α i) (β i) := by
  rw [betaMixture, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_nnreal_measure, integral_const_mul,
      integral_pow_mul_one_sub_pow_betaMeasure (hα i) (hβ i)]
    simp only [NNReal.smul_def, smul_eq_mul, mul_div_assoc, mul_assoc]
  · intro i _
    let : IsProbabilityMeasure (betaMeasure (α i) (β i)) :=
      isProbabilityMeasureBeta (hα i) (hβ i)
    have hs : ∀ᵐ ψ ∂betaMeasure (α i) (β i), ψ ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [betaMeasure, ae_withDensity_iff (show Measurable (betaPDF (α i) (β i)) from
        (measurable_betaPDFReal _ _).ennreal_ofReal)]
      exact ae_of_all _ fun ψ h =>
        ⟨lt_of_not_ge fun hψ => h (betaPDF_eq_zero_of_nonpos hψ),
          lt_of_not_ge fun hψ => h (betaPDF_eq_zero_of_one_le hψ)⟩
    refine Integrable.smul_measure_nnreal (Integrable.of_bound (by fun_prop) (n.choose k) ?_)
    filter_upwards [hs] with ψ hψ
    have h0 : 0 ≤ ψ := hψ.1.le
    have h1 : ψ ≤ 1 := hψ.2.le
    have hp : 0 ≤ 1 - ψ := sub_nonneg.mpr h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀ hp (sub_le_self _ h0))).trans
        (pow_le_one₀ h0 h1))

end Domains.Biology.Omics.SplicingBetaMixture
