/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.DonskerVaradhan
public import CSLibExt.MachineLearning.GeneralizationBounds.PACBayes

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

/-- **Oracle inequalities for the Gibbs posterior.** For a jointly measurable loss in `[0, 1]`,
a prior probability measure `P`, a data probability measure `D`, and an independent sample of
size `m > 0`, let `R` be the population risk and let `Qhat S` be the Gibbs posterior with density
proportional to `exp (-lam * empiricalRisk S)` relative to `P`. For `lam > 0` and `δ > 0`,
with probability at least `1 - δ`, simultaneously for every probability measure `Q` with finite
`KL(Q ‖ P)`, its population risk satisfies
`E_Qhat R ≤ E_Q R + 2 * KL(Q ‖ P) / lam + lam / (4 * m) + 2 * log (2 / δ) / lam`.
For each comparator `Q` fixed before sampling, the coefficient of `KL(Q ‖ P)` improves to `1`;
the exceptional event in this refinement may depend on `Q`.

Both confidence statements bound the outer measure of the failure event, so no measurability
of the event quantified over all comparators is assumed. The probability assumption on `D`
makes explicit the sampling law implicit in the population-risk notation.

Sources: P. Alquier, "User-friendly Introduction to PAC-Bayes Bounds", *Foundations and Trends
in Machine Learning* (2024), https://arxiv.org/abs/2110.11216; O. Catoni, *PAC-Bayesian
Supervised Classification: The Thermodynamics of Statistical Learning*, IMS (2007).
The prerequisites are `isGreatest_integral_sub_klDiv` and `catoni_pacBayes`. -/
theorem_wanted gibbsPosterior_oracle_inequalities
    {Θ 𝒵 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒵]
    (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure 𝒵) [IsProbabilityMeasure D]
    {ℓ : Θ → 𝒵 → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hℓ01 : ∀ θ z, ℓ θ z ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    let R : Θ → ℝ := fun θ => ∫ z, ℓ θ z ∂D
    let Qhat : (Fin m → 𝒵) → Measure Θ := fun S =>
      P.tilted (fun θ => -lam * ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)))
    ((Measure.pi fun _ : Fin m => D)
      {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
        ∫ θ, R θ ∂(Qhat S) ≤ ∫ θ, R θ ∂Q + 2 * (klDiv Q P).toReal / lam
          + lam / (4 * m) + 2 * Real.log (2 / δ) / lam} ≤ ENNReal.ofReal δ) ∧
    (∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ (∫ θ, R θ ∂(Qhat S) ≤ ∫ θ, R θ ∂Q + (klDiv Q P).toReal / lam
          + lam / (4 * m) + 2 * Real.log (2 / δ) / lam)} ≤ ENNReal.ofReal δ)

end MathlibExt.Probability.PACBayes

end
