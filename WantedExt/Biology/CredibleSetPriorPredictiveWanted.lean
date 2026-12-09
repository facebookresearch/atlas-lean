/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Kernel.Posterior
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.NormNum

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

Source: F. K. Mendes, R. Bouckaert, L. M. Carvalho and A. J. Drummond,
"How to validate a Bayesian evolutionary model", Systematic Biology 74(1) (2025),
158–175, coverage-validation section, Figure 3 and Table 2,
https://doi.org/10.1093/sysbio/syae064. -/
public theorem_wanted credibleSet_priorPredictive_coverage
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

end WantedExt.Biology.CredibleSetPriorPredictiveWanted
