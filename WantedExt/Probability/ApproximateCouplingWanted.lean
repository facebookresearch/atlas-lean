/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.Kantorovich
public import MathlibExt.Probability.ApproximateCoupling

public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.TotalVariationCoupling

/-- **Approximate coupling of discrete distributions.** Probability mass functions `μ` and `ν`
on any type, possibly infinite, are coupled within `ε ∈ [0, ∞]` exactly when a joint probability
mass function has their associated probability measures as marginals and disagreement probability
at most `ε`. Coupling within zero is equivalent to equality. The relation is symmetric, monotone
in the bound, and preserved by applying any common map.

The canonical measurable structure `⊤` lets the measure coupling predicate express the marginals
without imposing a measurability hypothesis on the underlying type.

Source: D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, American Mathematical Society,
second edition, 2017, §4.2, "Coupling and Total Variation Distance". -/
theorem_wanted coupledWithin_characterization_and_properties
    {α β : Type*} (μ ν : PMF α) (ε : ℝ≥0∞) :
    letI : MeasurableSpace α := ⊤
    (CoupledWithin μ ν ε ↔ ∃ ω : PMF (α × α),
      MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted.IsCoupling
        ⟨μ.toMeasure, inferInstance⟩ ⟨ν.toMeasure, inferInstance⟩
        ⟨ω.toMeasure, inferInstance⟩ ∧
      ω.toMeasure {x | x.1 ≠ x.2} ≤ ε) ∧
    (CoupledWithin μ ν 0 ↔ μ = ν) ∧
    (CoupledWithin μ ν ε ↔ CoupledWithin ν μ ε) ∧
    (∀ δ : ℝ≥0∞, ε ≤ δ → CoupledWithin μ ν ε → CoupledWithin μ ν δ) ∧
    (∀ f : α → β, CoupledWithin μ ν ε → CoupledWithin (μ.map f) (ν.map f) ε)

end MathlibExt.Probability.TotalVariationCoupling
