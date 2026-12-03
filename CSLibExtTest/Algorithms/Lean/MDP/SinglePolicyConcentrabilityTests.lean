/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SinglePolicyConcentrability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Single-policy concentrability tests

One state, two actions, discount `1/2`. The target always plays action `0`, giving occupancy
`(1, 0)`. Three normalized data laws give coefficients `1`, `2`, and `⊤`, respectively.
-/

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision

private abbrev Pair := Unit × Fin 2

private def toy : MDP Unit (Fin 2) ℝ where
  reward _ _ := 0
  prob _ _ _ := 1

private theorem toy_stochastic : toy.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [toy]⟩

private theorem discount_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem discount_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

private def target : Unit → Fin 2 := fun _ => 0
private noncomputable def start : PMF Unit := PMF.pure ()

private noncomputable def uniform : PMF Pair :=
  PMF.ofFintype (fun _ => 1 / 2) (by
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two]
    exact ENNReal.add_halves 1)

private noncomputable abbrev toyOccupancy : Pair → ℝ :=
  occupancy toy (1 / 2) toy_stochastic discount_nonneg discount_lt_one (detPolicy target)
    (isRowStochastic_detPolicy target) fun s => (start s).toReal

private noncomputable abbrev coefficient (μ : PMF Pair) : ℝ≥0∞ :=
  singlePolicyConcentrability toy (1 / 2) toy_stochastic discount_nonneg discount_lt_one
    target start μ

private theorem toyOccupancy_other : toyOccupancy ((), 1) = 0 := by
  simp [toyOccupancy, occupancy, detPolicy, target]

private theorem toyOccupancy_target : toyOccupancy ((), 0) = 1 := by
  have hstart : ∑ s : Unit, (start s).toReal = 1 := by simp [start]
  have h := sum_occupancy toy_stochastic discount_nonneg discount_lt_one
    (isRowStochastic_detPolicy target) hstart
  change ∑ p, toyOccupancy p = 1 at h
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fin.sum_univ_two] at h
  simpa [toyOccupancy_other] using h

/-- Exact data match, including the pair where both masses are zero. -/
example : coefficient (PMF.pure ((), 0)) = 1 := by
  apply (singlePolicyConcentrability_eq_one_iff toy_stochastic discount_nonneg discount_lt_one
    target start _).2
  rintro ⟨⟨⟩, a⟩
  change ENNReal.ofReal (toyOccupancy ((), a)) = PMF.pure (((), 0) : Pair) ((), a)
  fin_cases a <;> simp [toyOccupancy_target, toyOccupancy_other, PMF.pure_apply]

/-- Full coverage is not enough for a coefficient of `1`: the visited pair has only half the
required mass. The finite bound `2` is both sufficient and sharp. -/
example : coefficient uniform = 2 := by
  refine le_antisymm ?_ ?_
  · apply (singlePolicyConcentrability_le_iff toy_stochastic discount_nonneg discount_lt_one
      target start uniform ENNReal.ofNat_ne_top).2
    rintro ⟨⟨⟩, a⟩
    change ENNReal.ofReal (toyOccupancy ((), a)) ≤ 2 * (1 / 2)
    fin_cases a
    · simpa [toyOccupancy_target, two_mul] using (ENNReal.add_halves 1).ge
    · simp [toyOccupancy_other]
  · unfold coefficient singlePolicyConcentrability
    refine Finset.le_sup_of_le (Finset.mem_univ (((), 0) : Pair)) ?_
    change 2 ≤ ENNReal.ofReal (toyOccupancy ((), 0)) / (1 / 2)
    simp [toyOccupancy_target, one_div]

/-- The visited pair is absent from the data, so the coefficient is infinite. -/
example : coefficient (PMF.pure ((), 1)) = ⊤ := by
  refine top_unique (le_of_not_gt fun h => ?_)
  have hcover := (singlePolicyConcentrability_lt_top_iff toy_stochastic discount_nonneg
    discount_lt_one target start (PMF.pure ((), 1))).1 h
  have hzero : PMF.pure (((), 1) : Pair) ((), 0) = 0 := by simp [PMF.pure_apply]
  have hmass := hcover (((), 0) : Pair) hzero
  change ENNReal.ofReal (toyOccupancy ((), 0)) = 0 at hmass
  simp [toyOccupancy_target] at hmass

/-- Even the infinite constant cannot dominate a positive target mass at an uncovered pair. -/
example : ¬ ∀ p : Pair, ENNReal.ofReal (toyOccupancy p) ≤ ⊤ * PMF.pure (((), 1) : Pair) p := by
  intro h
  simpa [toyOccupancy_target, PMF.pure_apply] using h ((), 0)

end Cslib.Algorithms.Lean.MarkovDecision
