/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Independence.Basic

/-!
# Upper tails of sums of independent random variables

Let `X` and `Y` be independent random variables with values in an ordered commutative additive
monoid whose upper sets `{x | k ≤ x}` are measurable, such as `ℕ` or `ℝ`, and let `k₁`, `k₂` be
thresholds. The event `{X ≥ k₁} ∩ {Y ≥ k₂}` is contained in `{X + Y ≥ k₁ + k₂}`, and independence
makes its measure the product of the two tail measures, so
`P(X ≥ k₁) P(Y ≥ k₂) ≤ P(X + Y ≥ k₁ + k₂)`. The same argument gives
`∏ᵢ P(Xᵢ ≥ kᵢ) ≤ P(∑ᵢ Xᵢ ≥ ∑ᵢ kᵢ)` for a finite family of mutually independent random variables. No
measurability of the random variables themselves is needed: independence alone gives the product,
and the larger event is compared through the monotonicity of the measure.

## Main results

* `ProbabilityTheory.IndepFun.measure_ge_mul_measure_ge_le_measure_add_ge`: two variables.
* `ProbabilityTheory.iIndepFun.prod_measure_ge_le_measure_sum_ge`: a finite family.
* `ProbabilityTheory.IndepFun.measureReal_ge_mul_measureReal_ge_le_measureReal_add_ge` and
  `ProbabilityTheory.iIndepFun.prod_measureReal_ge_le_measureReal_sum_ge`: the same bounds for
  the real-valued measure of a finite measure.

## References

* J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, *Bounded search for de novo
  identification of degenerate cis-regulatory elements*, BMC Bioinformatics 7 (2006), 254,
  Lemma 1 and Corollary 1, <https://doi.org/10.1186/1471-2105-7-254>.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Finset

variable {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
  [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β] [ClosedIciTopology β]

/-- **Upper tail of a sum of two independent random variables.** Let `β` be an ordered
commutative additive monoid, such as `ℕ` or `ℝ`, whose σ-algebra contains the open sets of a
topology in which every set `{x | k ≤ x}` is closed. If `X` and `Y` are independent random
variables with values in `β` under the measure `μ`, then for all thresholds `k₁` and `k₂`,
`μ {X ≥ k₁} * μ {Y ≥ k₂} ≤ μ {X + Y ≥ k₁ + k₂}`; for a probability measure `P` this reads
`P(X + Y ≥ k₁ + k₂) ≥ P(X ≥ k₁) P(Y ≥ k₂)`.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de
novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254,
Lemma 1 (stated there for two independent random variables). -/
theorem IndepFun.measure_ge_mul_measure_ge_le_measure_add_ge {X Y : Ω → β}
    (hXY : IndepFun X Y μ) (k₁ k₂ : β) :
    μ {ω | k₁ ≤ X ω} * μ {ω | k₂ ≤ Y ω} ≤ μ {ω | k₁ + k₂ ≤ X ω + Y ω} :=
  calc μ {ω | k₁ ≤ X ω} * μ {ω | k₂ ≤ Y ω}
      = μ (X ⁻¹' Set.Ici k₁ ∩ Y ⁻¹' Set.Ici k₂) :=
        (hXY.measure_inter_preimage_eq_mul _ _ measurableSet_Ici measurableSet_Ici).symm
    _ ≤ μ {ω | k₁ + k₂ ≤ X ω + Y ω} := measure_mono fun _ hω => add_le_add hω.1 hω.2

/-- **Upper tail of a sum of finitely many independent random variables.** Let `β` be an
ordered commutative additive monoid, such as `ℕ` or `ℝ`, whose σ-algebra contains the open sets
of a topology in which every set `{x | k ≤ x}` is closed. If the random variables `X i` with
values in `β` are mutually independent under the measure `μ`, then for every finite set `s` of
indices and all thresholds `k i`,
`∏_{i ∈ s} μ {X i ≥ k i} ≤ μ {∑_{i ∈ s} X i ≥ ∑_{i ∈ s} k i}`; for a probability measure `P`
this reads `P(∑ᵢ Xᵢ ≥ ∑ᵢ kᵢ) ≥ ∏ᵢ P(Xᵢ ≥ kᵢ)`.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de
novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254,
Corollary 1 (stated there for independent random variables `X₁, …, Xₙ`). -/
theorem iIndepFun.prod_measure_ge_le_measure_sum_ge {X : ι → Ω → β} (hX : iIndepFun X μ)
    (s : Finset ι) (k : ι → β) :
    ∏ i ∈ s, μ {ω | k i ≤ X i ω} ≤ μ {ω | ∑ i ∈ s, k i ≤ ∑ i ∈ s, X i ω} :=
  calc ∏ i ∈ s, μ {ω | k i ≤ X i ω}
      = μ (⋂ i ∈ s, X i ⁻¹' Set.Ici (k i)) :=
        (hX.measure_inter_preimage_eq_mul s fun _ _ => measurableSet_Ici).symm
    _ ≤ μ {ω | ∑ i ∈ s, k i ≤ ∑ i ∈ s, X i ω} :=
        measure_mono fun _ hω => sum_le_sum fun i hi => Set.mem_iInter₂.1 hω i hi

-- The two-variable bound for the real-valued measure of a finite measure.
theorem IndepFun.measureReal_ge_mul_measureReal_ge_le_measureReal_add_ge [IsFiniteMeasure μ]
    {X Y : Ω → β} (hXY : IndepFun X Y μ) (k₁ k₂ : β) :
    μ.real {ω | k₁ ≤ X ω} * μ.real {ω | k₂ ≤ Y ω} ≤ μ.real {ω | k₁ + k₂ ≤ X ω + Y ω} := by
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (hXY.measure_ge_mul_measure_ge_le_measure_add_ge k₁ k₂)

-- The finite-family bound for the real-valued measure of a finite measure.
theorem iIndepFun.prod_measureReal_ge_le_measureReal_sum_ge [IsFiniteMeasure μ]
    {X : ι → Ω → β} (hX : iIndepFun X μ) (s : Finset ι) (k : ι → β) :
    ∏ i ∈ s, μ.real {ω | k i ≤ X i ω} ≤ μ.real {ω | ∑ i ∈ s, k i ≤ ∑ i ∈ s, X i ω} := by
  simp only [measureReal_def, ← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hX.prod_measure_ge_le_measure_sum_ge s k)

end ProbabilityTheory
