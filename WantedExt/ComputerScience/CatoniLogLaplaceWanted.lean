/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.DonskerVaradhanFormula
public import CSLibExt.MachineLearning.GeneralizationBounds.PACBayes
public import Mathlib.Analysis.Convex.Function

/-!
# Catoni's log-Laplace PAC-Bayes bound

The log-Laplace potential, its inverse expression, and uniform posterior risk bounds.
-/

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace MathlibExt.Probability.PACBayes

/-- For real `c,p`, Catoni's log-Laplace potential is `-log(1 - p*(1 - exp(-c)))/c`, used for
`c > 0` and `p ∈ [0,1]`. Division by zero returns zero. -/
noncomputable def catoniPotential (c p : ℝ) : ℝ :=
  -Real.log (1 - p * (1 - Real.exp (-c))) / c

/-- For real `c,y`, Catoni's inverse expression is `(1 - exp(-c*y))/(1 - exp(-c))`. Division by zero
returns zero. -/
noncomputable def catoniInverse (c y : ℝ) : ℝ :=
  (1 - Real.exp (-c * y)) / (1 - Real.exp (-c))

/-- **Catoni's log-Laplace PAC-Bayes bound.** For `c > 0`, the potential is convex and
strictly increasing on `[0, 1]`, lies below the identity, and maps `[0, 1]` onto itself with
inverse `catoniInverse c`. Its order equivalence uses the inverse expression at any real
threshold, including thresholds outside `[0, 1]`.

For any jointly measurable loss in `[0, 1]`, prior probability measure `P`, data probability
measure `D`, sample size `m > 0`, and `δ > 0`, with probability at least `1 - δ` over the
product sample law, every probability posterior `Q` of finite `KL(Q ‖ P)` satisfies the
potential bound, its inverse form, and its linearized refinement displayed below. A separate
probability guarantee of at least `1 - δ` gives the bound with denominator `m` for all
posteriors of zero empirical risk. These two guarantees need not use the same event; the
realizable refinement does not take a limit in the event depending on `c`. Failure events
are bounded by outer measure, so their measurability is not an additional hypothesis.

Source: O. Catoni, *PAC-Bayesian Supervised Classification: The Thermodynamics of Statistical
Learning*, Institute of Mathematical Statistics, 2007. -/
theorem_wanted catoni_pacBayes_logLaplace {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Icc 0 1) (catoniPotential c) ∧
    StrictMonoOn (catoniPotential c) (Icc 0 1) ∧
    (∀ p ∈ Icc 0 1, catoniPotential c p ≤ p) ∧
    MapsTo (catoniPotential c) (Icc 0 1) (Icc 0 1) ∧
    MapsTo (catoniInverse c) (Icc 0 1) (Icc 0 1) ∧
    (∀ p ∈ Icc 0 1, catoniInverse c (catoniPotential c p) = p) ∧
    (∀ y ∈ Icc 0 1, catoniPotential c (catoniInverse c y) = y) ∧
    (∀ p ∈ Icc 0 1, ∀ y : ℝ,
      catoniPotential c p ≤ y ↔ p ≤ catoniInverse c y) ∧
    (∀ (Θ Z : Type*) [MeasurableSpace Θ] [MeasurableSpace Z]
      (P : Measure Θ) [IsProbabilityMeasure P] (D : Measure Z) [IsProbabilityMeasure D]
      (ℓ : Θ → Z → ℝ) (_hℓ : Measurable (Function.uncurry ℓ))
      (_hℓ01 : ∀ θ z, ℓ θ z ∈ Icc 0 1) (m : ℕ) (_hm : 0 < m)
      (δ : ℝ) (_hδ : 0 < δ),
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          let populationRisk := ∫ θ, (∫ z, ℓ θ z ∂D) ∂Q
          let empiricalRisk := ∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q
          let complexity := (klDiv Q P).toReal + Real.log (1 / δ)
          catoniPotential c populationRisk ≤ empiricalRisk + complexity / (c * m) ∧
          populationRisk ≤ catoniInverse c (empiricalRisk + complexity / (c * m)) ∧
          populationRisk ≤ c / (1 - Real.exp (-c)) * empiricalRisk +
            complexity / (m * (1 - Real.exp (-c)))} ≤ ENNReal.ofReal δ ∧
      (Measure.pi fun _ : Fin m => D)
        {S | ¬ ∀ Q : Measure Θ, IsProbabilityMeasure Q → klDiv Q P ≠ ⊤ →
          (∫ θ, ((m : ℝ)⁻¹ * ∑ i, ℓ θ (S i)) ∂Q) = 0 →
          (∫ θ, (∫ z, ℓ θ z ∂D) ∂Q) ≤
            ((klDiv Q P).toReal + Real.log (1 / δ)) / m} ≤ ENNReal.ofReal δ)

end MathlibExt.Probability.PACBayes
