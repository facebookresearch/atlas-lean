/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.GMMDSZeroPatterns
import CSLibExt.Coding.LinearCode
import CSLibExt.InformationTheory.GMMDSZeroPatternsAdmissibleOfMdsGenerator
import Mathlib.Algebra.Field.Rat

/-!
# Tests for MDS generators satisfying the GM-MDS condition

Concrete instance over the rationals with two rows and three columns, plus corollaries
for singleton and full row sets.

## References

* S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018,
  §1 (the MDS condition and generic realization), <https://arxiv.org/abs/1803.02523>.
-/

public section

namespace CSLibExtTest.InformationTheory.GMMDSZeroPatternsAdmissibleOfMdsGenerator

open Cslib.CodingTheory

/-- Zero pattern with singletons on the off-diagonal. -/
def Z : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {1} else {0}

private def G : Matrix (Fin 2) (Fin 3) Rat :=
  fun i j => if i = 0 then (if j = 1 then 0 else 1) else (if j = 0 then 0 else 1)

private theorem hcheck : ∀ i, ∀ j ∈ Z i, G i j = 0 := by
  intro i j hj
  fin_cases i
  · simp [Z] at hj
    subst hj
    rfl
  · simp [Z] at hj
    subst hj
    rfl

private theorem hdim : Module.finrank Rat (LinearCode.ofGenerator G) = 2 := by
  have h0 : ∀ m : Fin 2 → Rat, Matrix.vecMul m G 0 = m 0 := by
    intro m
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    simp [G]
  have h1 : ∀ m : Fin 2 → Rat, Matrix.vecMul m G 1 = m 1 := by
    intro m
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    simp [G]
  have hinj : Function.Injective G.vecMulLinear := by
    intro m₁ m₂ h
    have e0 := congrFun h (0 : Fin 3)
    have e1 := congrFun h (1 : Fin 3)
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply] at e0
    rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply] at e1
    rw [h0, h0] at e0
    rw [h1, h1] at e1
    funext i
    fin_cases i
    · exact e0
    · exact e1
  rw [LinearCode.ofGenerator, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem hlower : ((2 : ℕ) : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist := by
  rw [LinearCode.minDist_eq_minWeight]
  rw [LinearCode.le_minWeight_iff]
  intro c hc hne
  obtain ⟨m, hm⟩ := LinearCode.mem_ofGenerator.mp hc
  have h0 : ∀ m : Fin 2 → Rat, Matrix.vecMul m G 0 = m 0 := by
    intro m
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    simp [G]
  have h1 : ∀ m : Fin 2 → Rat, Matrix.vecMul m G 1 = m 1 := by
    intro m
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    simp [G]
  have h2 : ∀ m : Fin 2 → Rat, Matrix.vecMul m G 2 = m 0 + m 1 := by
    intro m
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two]
    simp [G]
  have hm_ne : m ≠ 0 := by
    intro hm0
    subst hm0
    simp [LinearCode.encode] at hm
    exact hne hm.symm
  have hm0_or : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hm0 : m 0 = 0 := hcon.1
    have hm1 : m 1 = 0 := hcon.2
    have : m = 0 := by
      funext i
      fin_cases i
      · exact hm0
      · exact hm1
    exact hm_ne this
  have hnat : 2 ≤ hammingNorm c := by
    by_cases hm0 : m 0 = 0
    · have hm1 : m 1 ≠ 0 := by
        rcases hm0_or with h | h
        · exact absurd hm0 h
        · exact h
      have hc1 : c 1 ≠ 0 := by
        rw [← hm]
        change Matrix.vecMul m G 1 ≠ 0
        rw [h1]
        exact hm1
      have hc2 : c 2 ≠ 0 := by
        rw [← hm]
        change Matrix.vecMul m G 2 ≠ 0
        rw [h2, hm0, zero_add]
        exact hm1
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun j => c j ≠ 0) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · exact hc1
        · exact hc2
      have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := Finset.card_pair (by decide)
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      exact hle
    · by_cases hm1 : m 1 = 0
      · have hc0 : c 0 ≠ 0 := by
          rw [← hm]
          change Matrix.vecMul m G 0 ≠ 0
          rw [h0]
          exact hm0
        have hc2 : c 2 ≠ 0 := by
          rw [← hm]
          change Matrix.vecMul m G 2 ≠ 0
          rw [h2, hm1, add_zero]
          exact hm0
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun j => c j ≠ 0) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl
          · exact hc0
          · exact hc2
        have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := Finset.card_pair (by decide)
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        exact hle
      · have hc0 : c 0 ≠ 0 := by
          rw [← hm]
          change Matrix.vecMul m G 0 ≠ 0
          rw [h0]
          exact hm0
        have hc1 : c 1 ≠ 0 := by
          rw [← hm]
          change Matrix.vecMul m G 1 ≠ 0
          rw [h1]
          exact hm1
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun j => c j ≠ 0) := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hj with rfl | rfl
          · exact hc0
          · exact hc1
        have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := Finset.card_pair (by decide)
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        exact hle
  exact WithTop.coe_le_coe.mpr hnat

private theorem hupper : (LinearCode.ofGenerator G).minDist ≤ ((2 : ℕ) : ℕ∞) := by
  have hmem : G.row 0 ∈ LinearCode.ofGenerator G := by
    have h : Matrix.vecMul ((Pi.single (0 : Fin 2) (1 : Rat)) : Fin 2 → Rat) G = G.row 0 :=
      Matrix.single_one_vecMul 0 G
    rw [← h]
    exact LinearCode.encode_mem_ofGenerator G _
  have hne : G.row 0 ≠ 0 := by
    intro hz
    have h1 := congrFun hz (0 : Fin 3)
    simp [G] at h1
  have hnorm : hammingNorm (G.row 0) = 2 := by decide
  have hdist_eq : hammingDist (0 : Fin 3 → Rat) (G.row 0) = 2 := by
    rw [hammingDist_zero_left]
    exact hnorm
  have hle := LinearCode.minDist_le (LinearCode.ofGenerator G).zero_mem hmem
    (fun h => hne h.symm)
  rw [hdist_eq] at hle
  exact hle

private theorem hdist : (LinearCode.ofGenerator G).minDist = ((2 : ℕ) : ℕ∞) :=
  le_antisymm hupper hlower

/-- The off-diagonal singleton pattern is admissible via its MDS generator. -/
theorem parity_check_admissible : GMMDS.IsAdmissible Z :=
  GMMDS.admissible_of_mds_generator (by decide) (by decide) Z G hcheck hdim hdist

/-- Singleton row sets meet the GM-MDS bound. -/
theorem gm_mds_singletons (i : Fin 2) :
    (Finset.univ.filter (fun j => ∀ i' ∈ ({i} : Finset (Fin 2)), j ∈ Z i')).card
      + ({i} : Finset (Fin 2)).card ≤ 2 :=
  parity_check_admissible {i} ⟨i, Finset.mem_singleton_self i⟩

/-- The full row set meets the GM-MDS bound. -/
theorem gm_mds_full_set :
    ((Finset.univ : Finset (Fin 3)).filter
        (fun j => ∀ i ∈ (Finset.univ : Finset (Fin 2)), j ∈ Z i)).card
      + (Finset.univ : Finset (Fin 2)).card ≤ 2 :=
  parity_check_admissible Finset.univ ⟨0, Finset.mem_univ 0⟩

end CSLibExtTest.InformationTheory.GMMDSZeroPatternsAdmissibleOfMdsGenerator
