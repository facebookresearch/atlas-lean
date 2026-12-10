/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.DonskerVaradhanFormula
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.InformationTheory.BinaryRelativeEntropy

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

/-- **Seeger's PAC-Bayes-kl bound for binary losses.** For a jointly measurable loss with
values in `{0, 1}`, a prior `P` fixed before an i.i.d. sample of size `m ≥ 1`, and
`0 < δ < 1`, outside a set of outer probability at most `δ`, simultaneously every posterior
probability measure `Q` with finite `KL(Q ‖ P)` satisfies
`kl(E_Q L_S ‖ E_Q L_D) ≤ (KL(Q ‖ P) + log((m + 1) / δ)) / m`.
Here `L_D θ = ∫ ℓ θ z dD` and `L_S θ = (1 / m) ∑ᵢ ℓ θ (S i)`.

On the same event, if the hypothesis space is countable and every subset is measurable,
every `i` with `P {i} > 0` satisfies
`kl(L_S i ‖ L_D i) ≤ (log(1 / P {i}) + log((m + 1) / δ)) / m`.
Binary relative entropy is KL between Bernoulli measures on `Bool`, in nats, retaining
infinite endpoint values. The unit-interval parameters are tied to the risks by equalities.
The outer-measure formulation requires no measurability assumption on the event quantified
over all posteriors, and permits posteriors chosen from the sample.

Source: M. Seeger, "PAC-Bayesian Generalisation Error Bounds for Gaussian Process
Classification", Journal of Machine Learning Research 3 (2002), Theorem 1.
The change-of-measure prerequisite is
`MathlibExt.InformationTheory.DonskerVaradhan.klDiv_eq_iSup`. -/
public theorem_wanted seeger_pacBayes_kl {Θ Z : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
    (ℓ : Θ → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ))
    (hbinary : ∀ θ z, ℓ θ z = 0 ∨ ℓ θ z = 1)
    (m : ℕ) [NeZero m] (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let L_D := CSLibExt.MachineLearning.GeneralizationBounds.risk ℓ D
    let L_S := fun S : Fin m → Z => CSLibExt.MachineLearning.GeneralizationBounds.empiricalRisk ℓ S
    let posteriorBound := fun S : Fin m → Z =>
      ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∃ q p : unitInterval,
          (q : ℝ) = ∫ θ, L_S S θ ∂Q ∧ (p : ℝ) = ∫ θ, L_D θ ∂Q ∧
          MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
            ENNReal.ofReal (((klDiv Q P).toReal + Real.log (((m : ℝ) + 1) / δ)) / m)
    let pointMassBound := fun S : Fin m → Z =>
      Countable Θ → (∀ A : Set Θ, MeasurableSet A) →
        ∀ i : Θ, 0 < P {i} → ∃ q p : unitInterval,
          (q : ℝ) = L_S S i ∧ (p : ℝ) = L_D i ∧
          MathlibExt.InformationTheory.binaryRelativeEntropy q p ≤
            ENNReal.ofReal ((Real.log (1 / (P {i}).toReal) +
              Real.log (((m : ℝ) + 1) / δ)) / m)
    (Measure.pi fun _ : Fin m => D)
      {S | ¬ (posteriorBound S ∧ pointMassBound S)} ≤ ENNReal.ofReal δ

end MathlibExt.Probability.PACBayes
