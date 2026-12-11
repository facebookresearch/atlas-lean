/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.NormNum

import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Statistics.ExactTests.BinomialTest

/-!
# Nominal coverage under the prior predictive

`WantedExt.Biology.CredibleSetPriorPredictiveWanted.coverageCount` counts the replicates
whose parameters belong to the credible sets selected by their data.

## Main results

* `WantedExt.Biology.CredibleSetPriorPredictiveWanted.credibleSet_priorPredictive_coverage`:
  on a nonempty standard Borel parameter space with a probability prior and Markov likelihood,
  a Markov posterior version agreeing almost everywhere with the canonical posterior gives
  nominal joint coverage for jointly measurable credible events of constant credibility
  strictly between zero and one. Independent, almost-everywhere measurable replicates with
  the joint law have a binomial coverage count, with exact quantile brackets for 100 replicates
  and credibility 19 / 20.

The proof uses the posterior joint-law identity, measurable versions of the replicates and
`ProbabilityTheory.iIndepSet.hasLaw_ncard_binomial`, and exact finite sums for the quantiles.

## References

F. K. Mendes, R. Bouckaert, L. M. Carvalho and A. J. Drummond,
"How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025),
158–175, coverage-validation section, Figure 3 and Table 2,
https://doi.org/10.1093/sysbio/syae064.
-/

@[expose] public section

namespace WantedExt.Biology.CredibleSetPriorPredictiveWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def coverageCount {Θ D Ω : Type*} {n : ℕ} (I : D → Set Θ)
    (X : Fin n → Ω → Θ × D) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => (X i ω).1 ∈ I (X i ω).2).card

/-- **Nominal coverage of credible sets under the prior predictive.** On a nonempty
standard Borel parameter space, let `μ` be a probability prior, `κ` a Markov likelihood,
and `η` any Markov posterior version agreeing with `κ†μ` almost everywhere under the data
marginal. If the coverage event is jointly measurable and `η d (I d) = α` for every datum,
where `0 < α < 1`, its probability under the joint generative law `μ ⊗ₘ κ` equals `α`.
For every `n`, independent replicates with this joint law have a coverage count with law
`binomial n α`. For `n = 100` and `α = 19 / 20`, the equal-tailed central 95% quantile
endpoints are `90` and `99`: each quantile is the smallest natural number whose cumulative
probability reaches respectively `1 / 40` and `39 / 40`.

This generalises the coverage statement of Mendes et al. 2025 (stated there for credible intervals).

Source: F. K. Mendes, R. Bouckaert, L. M. Carvalho and A. J. Drummond,
"How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025),
158–175, coverage-validation section, Figure 3 and Table 2,
https://doi.org/10.1093/sysbio/syae064. -/
public theorem credibleSet_priorPredictive_coverage
    {Θ D : Type*} [MeasurableSpace Θ] [MeasurableSpace D]
    [StandardBorelSpace Θ] [Nonempty Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (κ : Kernel Θ D) [IsMarkovKernel κ]
    (η : Kernel D Θ) [IsMarkovKernel η]
    (hposterior : η =ᵐ[κ ∘ₘ μ] κ†μ)
    (α : unitInterval) (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (I : D → Set Θ) (hI : MeasurableSet {z : Θ × D | z.1 ∈ I z.2})
    (hcred : ∀ d, η d (I d) = ENNReal.ofReal (α : ℝ)) :
    (μ ⊗ₘ κ) {z : Θ × D | z.1 ∈ I z.2} = ENNReal.ofReal (α : ℝ) ∧
    (∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → Θ × D),
      iIndepFun X P →
        (∀ i, HasLaw (X i) (μ ⊗ₘ κ) P) →
        HasLaw (coverageCount I X) (binomial n α) P) ∧
    (let B := binomial 100 (⟨19 / 20, by norm_num⟩ : unitInterval)
     B (Set.Iic 89) < (1 / 40 : ℝ≥0∞) ∧
       (1 / 40 : ℝ≥0∞) ≤ B (Set.Iic 90) ∧
       B (Set.Iic 98) < (39 / 40 : ℝ≥0∞) ∧
       (39 / 40 : ℝ≥0∞) ≤ B (Set.Iic 99))
    := by
  have hα : (α : ℝ) ∈ Set.Icc 0 1 := ⟨hα0.le, hα1.le⟩
  have hcoverage : (μ ⊗ₘ κ) {z : Θ × D | z.1 ∈ I z.2} =
      ENNReal.ofReal (α : ℝ) := by
    have hs : MeasurableSet {z : D × Θ | z.2 ∈ I z.1} := hI.preimage measurable_swap
    have hjoint : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap :=
      (Measure.compProd_congr hposterior).trans compProd_posterior_eq_map_swap
    have heval := congrArg (fun ν : Measure (D × Θ) => ν {z | z.2 ∈ I z.1}) hjoint
    rw [Measure.map_apply measurable_swap hs, Measure.compProd_apply hs] at heval
    change (∫⁻ d, η d (I d) ∂(κ ∘ₘ μ)) =
      (μ ⊗ₘ κ) {z : Θ × D | z.1 ∈ I z.2} at heval
    rw [← heval]
    simp only [hcred, lintegral_const, measure_univ, mul_one]
  refine ⟨hcoverage, ?_, ?_⟩
  · intro n Ω _ P _ X hIndep hLaw
    classical
    let Y : Fin n → Ω → Θ × D := fun i => (hLaw i).aemeasurable.mk (X i)
    have hXY (i : Fin n) : X i =ᵐ[P] Y i := (hLaw i).aemeasurable.ae_eq_mk
    have hY (i : Fin n) : Measurable (Y i) := (hLaw i).aemeasurable.measurable_mk
    have hYLaw (i : Fin n) : HasLaw (Y i) (μ ⊗ₘ κ) P := (hLaw i).congr (hXY i).symm
    have hYIndep : iIndepFun Y P := hIndep.congr hXY
    let E : Fin n → Set Ω := fun i => {ω | (Y i ω).1 ∈ I (Y i ω).2}
    have hE (i : Fin n) : MeasurableSet (E i) := hI.preimage (hY i)
    have hEIndep : iIndepSet E P := by
      apply (iIndepSet_iff_meas_biInter hE).2
      intro s
      exact hYIndep.measure_inter_preimage_eq_mul s (fun _ _ => hI)
    have hprob (i : Fin n) : P.real (E i) = (α : ℝ) := by
      rw [measureReal_def, (hYLaw i).measure_eq hI, hcoverage,
        ENNReal.toReal_ofReal hα.1]
    have hcount := hEIndep.hasLaw_ncard_binomial hE hprob
    have hcountY : HasLaw (coverageCount I Y) (binomial n α) P := by
      convert hcount using 1
      ext ω
      simp [coverageCount, E, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    apply hcountY.congr
    filter_upwards [Filter.eventually_all.2 hXY] with ω hω
    unfold coverageCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hω i]
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      first
      | rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
      | rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      rw [← measureReal_def]
      norm_num [MathlibExt.Probability.Statistics.ExactTests.binomial_real_Iic,
        binomTail, Finset.sum_Icc_succ_top, Nat.choose_eq_factorial_div_factorial]

end WantedExt.Biology.CredibleSetPriorPredictiveWanted
