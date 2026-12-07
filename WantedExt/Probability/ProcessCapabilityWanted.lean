/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.OperationsResearch.QualityControl.ProcessCapability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open OperationsResearch.QualityControl (processCapabilityIndices)

namespace WantedExt.Probability.ProcessCapabilityWanted

/-- **Population process capability indices.** For ordered specification limits and positive
population standard deviation, `Cₚ` is the specification width divided by six standard
deviations, and `Cₚₖ` is the minimum of the two one-sided three-standard-deviation ratios.
Its midpoint penalty gives `Cₚₖ ≤ Cₚ`, with equality exactly at the midpoint; coincident
limits give `Cₚ = 0` and `Cₚₖ ≤ 0`. Positive affine changes of units preserve the pass
event and both indices, while negative slopes swap the transformed limits. Reversed
original limits give an empty pass event and are excluded from the capability interpretation.
The limits `[7, 13]` with standard deviation `1` give `(Cₚ, Cₚₖ) = (1, 1)` at mean `10`
and `Cₚₖ = 2/3` at mean `11`.

The moment clause represents a quality characteristic with finite second moment under a
probability measure, so its mean and standard deviation are genuine population moments.
The algebraic clauses require no distributional assumption. Replacing these moments by
sample estimates requires a separate inference result.

Source: NIST/SEMATECH, *e-Handbook of Statistical Methods*, §6.1.6,
https://www.itl.nist.gov/div898/handbook/pmc/section1/pmc16.htm. -/
public theorem_wanted processCapabilityIndices_population :
    (∀ (L U μ σ : ℝ), L ≤ U → 0 < σ →
      let C := processCapabilityIndices L U μ σ
      let m := (L + U) / 2
      C.1 = (U - L) / (6 * σ) ∧
      C.2 = min ((U - μ) / (3 * σ)) ((μ - L) / (3 * σ)) ∧
      C.2 = C.1 - |μ - m| / (3 * σ) ∧
      C.2 ≤ C.1 ∧ (C.2 = C.1 ↔ μ = m) ∧
      (L = U → C.1 = 0 ∧ C.2 ≤ 0) ∧
      ∀ (a b : ℝ), 0 < b →
        processCapabilityIndices (a + b * L) (a + b * U) (a + b * μ) (b * σ) = C) ∧
    (∀ (Ω : Type*) (X : Ω → ℝ) (L U a b : ℝ),
      (0 < b → {ω | L ≤ X ω ∧ X ω ≤ U} =
        {ω | a + b * L ≤ a + b * X ω ∧ a + b * X ω ≤ a + b * U}) ∧
      (b < 0 → {ω | L ≤ X ω ∧ X ω ≤ U} =
        {ω | a + b * U ≤ a + b * X ω ∧ a + b * X ω ≤ a + b * L}) ∧
      (U < L → {ω | L ≤ X ω ∧ X ω ≤ U} = ∅)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), MemLp X 2 P → 0 < populationSD P X →
      ∀ (L U : ℝ), L ≤ U → ∀ (a b : ℝ), 0 < b →
      let μ := ∫ ω, X ω ∂P
      let σ := populationSD P X
      let Y := fun ω => a + b * X ω
      (∫ ω, Y ω ∂P) = a + b * μ ∧ populationSD P Y = b * σ ∧
      processCapabilityIndices (a + b * L) (a + b * U) (∫ ω, Y ω ∂P)
          (populationSD P Y) = processCapabilityIndices L U μ σ) ∧
    processCapabilityIndices 7 13 10 1 = (1, 1) ∧
    (processCapabilityIndices 7 13 11 1).2 = (2 : ℝ) / 3

end WantedExt.Probability.ProcessCapabilityWanted
