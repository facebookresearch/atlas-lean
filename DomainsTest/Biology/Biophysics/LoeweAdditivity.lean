/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.LoeweAdditivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Segment

/-!
# Tests of Loewe additivity

Concrete distinct linear response curves test inverse uniqueness, isobole geometry, strict
decrease, all three effect classifications, and each case with a zero dose component.
Distinct Hill baselines and upper bounds test interior attainment, excluded endpoints, and
explicit combination indices with a negative dose component and a non-unit Hill coefficient.

## Main results

* `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_inverse_unique`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_isobole`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_index_decreases`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_classifications`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.single_agent_decreases`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_interior_attained`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_endpoints_excluded`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_signed_index`
* `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_nonunit_exponent_index`
-/

namespace DomainsTest.Biology.Biophysics.LoeweAdditivity

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open Domains.Biology.Biophysics.CombinationIndex
open Domains.Biology.Biophysics.LoeweAdditivity

private noncomputable def linearResponse : Fin 2 → ℝ → ℝ := ![id, fun C => C / 2]

private noncomputable def linearInverse : Fin 2 → ℝ → ℝ := ![id, fun y => 2 * y]

private theorem linearResult (x : Fin 2 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hNonzero : 0 < x 0 ∨ 0 < x 1) :
    (∀ j y, y ∈ Set.Ioc 0 1 → ∀ C ∈ Set.Ici 0,
      linearResponse j C = y ↔ C = linearInverse j y) ∧
    (∀ y ∈ Set.Ioc 0 1, ∀ u v : ℝ,
      (0 ≤ u ∧ 0 ≤ v ∧ u / linearInverse 0 y + v / linearInverse 1 y = 1) ↔
        (u, v) ∈ segment ℝ (linearInverse 0 y, 0) (0, linearInverse 1 y)) ∧
    StrictAntiOn (combinationIndex linearInverse x) (Set.Ioc 0 1) ∧
    (∀ yL ∈ Set.Ioc 0 1, combinationIndex linearInverse x yL = 1 →
      ∀ yc ∈ Set.Ioc 0 1,
      (combinationIndex linearInverse x yc = 1 ↔ yc = yL) ∧
      (combinationIndex linearInverse x yc < 1 ↔ yL < yc) ∧
      (1 < combinationIndex linearInverse x yc ↔ yc < yL)) :=
  loeweAdditivity_characterization.1 linearResponse linearInverse
    (fun _ => Set.Ici 0) (Set.Ioc 0 1) x
    (fun _ hy => ⟨hy.1.le, hy.2⟩) (fun _ _ hy => hy)
    (by
      intro j
      fin_cases j <;> intro a _ha b _hb hab <;> dsimp [linearResponse] <;> linarith)
    (by
      intro j y hy
      have hypos : 0 < y := hy.1
      fin_cases j <;> dsimp [linearInverse, linearResponse]
      · exact ⟨hy.1.le, hy.1, rfl⟩
      · exact ⟨mul_nonneg (by norm_num) hypos.le, mul_pos (by norm_num) hypos, by ring⟩)
    hx hNonzero

private theorem mixedDose_nonneg : ∀ j : Fin 2, 0 ≤ (![1 / 4, 1 / 2] : Fin 2 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_inverse_unique`: The second linear agent requires twice the concentration for effect `1 / 2`. -/
theorem linear_inverse_unique (C : ℝ) (hC : 0 ≤ C) : C / 2 = 1 / 2 ↔ C = 1 := by
  have h := (linearResult (![1 / 4, 1 / 2]) mixedDose_nonneg
    (Or.inl (by norm_num))).1 1 (1 / 2) (by norm_num) C hC
  simpa [linearResponse, linearInverse] using h

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_isobole`: An interior mixture lies on the unit isobole for effect `1 / 2`. -/
theorem linear_isobole :
    ((1 / 4, 1 / 2) : ℝ × ℝ) ∈ segment ℝ (1 / 2, 0) (0, 1) := by
  have h := (linearResult (![1 / 4, 1 / 2]) mixedDose_nonneg
    (Or.inl (by norm_num))).2.1 (1 / 2) (by norm_num) (1 / 4) (1 / 2)
  have hmem := h.mp (by norm_num [linearInverse])
  simpa [linearInverse] using hmem

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_index_decreases`: Increasing the effect strictly decreases the index for two positive doses. -/
theorem linear_index_decreases :
    combinationIndex linearInverse (![1 / 4, 1 / 2]) (3 / 4) <
      combinationIndex linearInverse (![1 / 4, 1 / 2]) (1 / 4) := by
  exact (linearResult (![1 / 4, 1 / 2]) mixedDose_nonneg
    (Or.inl (by norm_num))).2.2.1 (by norm_num) (by norm_num) (by norm_num)

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.linear_classifications`: The additive effect and effects on either side exercise all three classifications. -/
theorem linear_classifications :
    combinationIndex linearInverse (![1 / 4, 1 / 2]) (1 / 2) = 1 ∧
    1 < combinationIndex linearInverse (![1 / 4, 1 / 2]) (1 / 4) ∧
    combinationIndex linearInverse (![1 / 4, 1 / 2]) (3 / 4) < 1 := by
  have hL : combinationIndex linearInverse (![1 / 4, 1 / 2]) (1 / 2) = 1 := by
    norm_num [combinationIndex, linearInverse]
  have classify := (linearResult (![1 / 4, 1 / 2]) mixedDose_nonneg
    (Or.inl (by norm_num))).2.2.2 (1 / 2) (by norm_num) hL
  exact ⟨(classify (1 / 2) (by norm_num)).1.mpr rfl,
    (classify (1 / 4) (by norm_num)).2.2.mpr (by norm_num),
    (classify (3 / 4) (by norm_num)).2.1.mpr (by norm_num)⟩

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.single_agent_decreases`: Either agent alone gives strict decrease, including a zero dose for the other agent. -/
theorem single_agent_decreases :
    combinationIndex linearInverse (![1 / 2, 0]) (3 / 4) <
      combinationIndex linearInverse (![1 / 2, 0]) (1 / 4) ∧
    combinationIndex linearInverse (![0, 1]) (3 / 4) <
      combinationIndex linearInverse (![0, 1]) (1 / 4) := by
  constructor
  · exact (linearResult (![1 / 2, 0]) (by intro j; fin_cases j <;> norm_num)
      (Or.inl (by norm_num))).2.2.1 (by norm_num) (by norm_num) (by norm_num)
  · exact (linearResult (![0, 1]) (by intro j; fin_cases j <;> norm_num)
      (Or.inr (by norm_num))).2.2.1 (by norm_num) (by norm_num) (by norm_num)

private noncomputable def hillBaseline : Fin 2 → ℝ := ![0, 1 / 4]

private noncomputable def hillUpper : Fin 2 → ℝ := ![1, 3 / 4]

private noncomputable def hillHalf : Fin 2 → ℝ := ![1, 2]

private theorem hillResult :
    (∀ j y, (∃ C : ℝ, 0 < C ∧
      response (hillBaseline j) (hillUpper j - hillBaseline j) (hillHalf j) 1 C = y) ↔
      y ∈ Set.Ioo (hillBaseline j) (hillUpper j)) ∧
    (∀ (x : Fin 2 → ℝ) y,
      y ∈ Set.Ioo (max (hillBaseline 0) (hillBaseline 1))
        (min (hillUpper 0) (hillUpper 1)) →
      combinationIndex (fun j => inverseConcentration (hillBaseline j)
        (hillUpper j - hillBaseline j) (hillHalf j) 1) x y =
      (x 0 / hillHalf 0) * ((y - hillBaseline 0) / (hillUpper 0 - y)) ^ (-1 / (1 : ℝ)) +
      (x 1 / hillHalf 1) * ((y - hillBaseline 1) / (hillUpper 1 - y)) ^ (-1 / (1 : ℝ))) :=
  loeweAdditivity_characterization.2 hillBaseline hillUpper hillHalf (fun _ => 1)
    (by intro j; fin_cases j <;> norm_num [hillBaseline, hillUpper, hillHalf])

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_interior_attained`: Effect `1 / 2` is attained by both distinct Hill curves. -/
theorem hill_interior_attained :
    (∃ C : ℝ, 0 < C ∧ response 0 1 1 1 C = 1 / 2) ∧
    (∃ C : ℝ, 0 < C ∧ response (1 / 4) (1 / 2) 2 1 C = 1 / 2) := by
  constructor
  · simpa [hillBaseline, hillUpper, hillHalf] using
      (hillResult.1 0 (1 / 2)).mpr (by norm_num [hillBaseline, hillUpper])
  · have ht := (hillResult.1 1 (1 / 2)).mpr (by norm_num [hillBaseline, hillUpper])
    norm_num [hillBaseline, hillUpper, hillHalf] at ht
    exact ht

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_endpoints_excluded`: Both endpoints of the second Hill agent's range are excluded for positive doses. -/
theorem hill_endpoints_excluded :
    ¬ (∃ C : ℝ, 0 < C ∧ response (1 / 4) (1 / 2) 2 1 C = 1 / 4) ∧
    ¬ (∃ C : ℝ, 0 < C ∧ response (1 / 4) (1 / 2) 2 1 C = 3 / 4) := by
  have hlo := hillResult.1 1 (1 / 4)
  have hhi := hillResult.1 1 (3 / 4)
  norm_num [hillBaseline, hillUpper, hillHalf] at hlo hhi
  exact ⟨fun ⟨C, hC, heq⟩ => hlo C hC heq,
    fun ⟨C, hC, heq⟩ => hhi C hC heq⟩

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_signed_index`: The explicit index holds for an arbitrary dose vector, including a negative component. -/
theorem hill_signed_index :
    combinationIndex
      (fun j => inverseConcentration (hillBaseline j) (hillUpper j - hillBaseline j)
        (hillHalf j) 1) (![-1, 2]) (1 / 2) = 0 := by
  have h := hillResult.2 (![-1, 2]) (1 / 2)
    (by norm_num [hillBaseline, hillUpper])
  norm_num [hillBaseline, hillUpper, hillHalf] at h
  exact h

/-- `DomainsTest.Biology.Biophysics.LoeweAdditivity.hill_nonunit_exponent_index`: A Hill coefficient of `2` contributes the nontrivial factor `4 ^ (-1 / 2) = 1 / 2`. -/
theorem hill_nonunit_exponent_index :
    combinationIndex
      (fun j => inverseConcentration (hillBaseline j) (hillUpper j - hillBaseline j)
        (hillHalf j) ((![1, 2] : Fin 2 → ℝ) j)) (![-1, 2]) (13 / 20) = -1 / 26 := by
  have h := (loeweAdditivity_characterization.2 hillBaseline hillUpper hillHalf
    (![1, 2]) (by intro j; fin_cases j <;> norm_num [hillBaseline, hillUpper, hillHalf])).2
    (![-1, 2]) (13 / 20) (by norm_num [hillBaseline, hillUpper])
  have hpow : (4 : ℝ) ^ (-1 / (2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  norm_num [hillBaseline, hillUpper, hillHalf, Real.rpow_neg_one, hpow] at h
  simpa only [hillBaseline, hillUpper, hillHalf, neg_div] using h

end DomainsTest.Biology.Biophysics.LoeweAdditivity
