/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Tests for the law of total probability for a countable partition

The fibres of a real random variable with countably many values, as in the discrete case of the
CDIS course's sweeping formula (Probabilités III, "Formule de balayage conditionnel"), and a
family that misses part of the space, for which the formula fails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExtTest.Probability.ConditionalProbability

/-- Use: if a real random variable `X` takes its values in a countable set `I`, then
`P(Y ∈ B) = ∑_{x ∈ I} P(Y ∈ B | X = x) P(X = x)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {I : Set ℝ} (hI : I.Countable) (hXI : ∀ ω, X ω ∈ I)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P (Y ⁻¹' B) = ∑' x : I, P[Y ⁻¹' B | X ⁻¹' {(x : ℝ)}] * P (X ⁻¹' {(x : ℝ)}) := by
  have : Countable I := hI.to_subtype
  refine measure_eq_tsum_cond_mul (fun x ↦ hX (measurableSet_singleton _)) ?_
    (Filter.Eventually.of_forall fun ω ↦ mem_iUnion.2 ⟨⟨X ω, hXI ω⟩, mem_singleton _⟩) (hY hB)
  intro x y hxy
  exact Disjoint.preimage _ (disjoint_singleton.2 fun h ↦ hxy (Subtype.ext h))

/-- Use (Bayes' formula for a countable partition, as the CDIS course states it in Probabilités I,
"Formule de Bayes"): `P(Bᵢ | A) = P(A | Bᵢ) P(Bᵢ) / ∑ₙ P(A | Bₙ) P(Bₙ)`. -/
example {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → Set Ω} (hB : ∀ n, MeasurableSet (B n)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : ∀ ω, ω ∈ ⋃ n, B n) {A : Set Ω} (hA : MeasurableSet A) (i : ι) :
    P[B i | A] = P[A | B i] * P (B i) / ∑' n, P[A | B n] * P (B n) := by
  rw [← measure_eq_tsum_cond_mul hB hdisj (Filter.Eventually.of_forall hcover) hA,
    cond_eq_inv_mul_cond_mul hA (hB i), div_eq_mul_inv]
  ring

/-- Boundary: the covering hypothesis cannot be dropped. On two points with the counting measure,
the single event `{0}` gives `∑ = 1` while the whole space has measure `2`. -/
example : (Measure.count : Measure (Fin 2)) univ ≠
    ∑' _ : Unit, (Measure.count : Measure (Fin 2))[univ | {0}] *
      (Measure.count : Measure (Fin 2)) {0} := by
  simp [cond_apply, Measure.count_apply_finite]

end MathlibExtTest.Probability.ConditionalProbability
