/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Independence.ProductBlocks

/-!
# Tests for events on disjoint blocks of coordinates

Three independent coordinates with values in `Bool`: an event about coordinate `0` and an event
about coordinate `1` are independent, and the first two coordinates are both `true` with the
product of the two masses. For pairwise independent events (`c = 1`), the second-moment bound
reads `P (fewer than K₀ occur) ≤ μ / (μ - K₀)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest.Probability.Independence.ProductBlocks

/-- An event about coordinate `0` and an event about coordinate `1` are independent. -/
example (μ : Fin 3 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ ({w | w 0 = true} ∩ {w | w 1 = false}) =
      Measure.pi μ {w | w 0 = true} * Measure.pi μ {w | w 1 = false} :=
  Measure.pi_inter_eq_mul_of_dependsOn μ (s := {0}) (t := {1}) (by decide)
    (fun w w' h hw => by simpa [← h 0 (Finset.mem_singleton_self 0)] using hw)
    (fun w w' h hw => by simpa [← h 1 (Finset.mem_singleton_self 1)] using hw)

/-- The first two coordinates are both `true` with probability `μ 0 {true} * μ 1 {true}`. -/
example (μ : Fin 3 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ {w | ∀ e ∈ ({0, 1} : Finset (Fin 3)), w e = true} =
      μ 0 {true} * μ 1 {true} := by
  rw [Measure.pi_setOf_forall_mem_eq, Finset.prod_pair (by decide)]

open Classical in
/-- For pairwise independent events (`c = 1`), fewer than `K₀ < μ` of them occur with
probability at most `μ / (μ - K₀)²`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Finset ℕ) (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.real (F i ∩ F j) = P.real (F i) * P.real (F j))
    (K₀ : ℕ) (hμ : (K₀ : ℝ) < ∑ i ∈ S, P.real (F i)) :
    P.real {ω | (S.filter (fun i => ω ∈ F i)).card < K₀} ≤
      (∑ i ∈ S, P.real (F i)) / ((∑ i ∈ S, P.real (F i)) - K₀) ^ 2 := by
  have h := measureReal_card_filter_lt_le P S F hF zero_le_one
    (fun i hi j hj hij => by rw [hpair i hi j hj hij, one_mul]) K₀ hμ
  simpa using h

end MathlibExtTest.Probability.Independence.ProductBlocks
