/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VisitAndReturnSIR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the visit-and-return SIR model

Two regions have two residents at home and one visitor in each location. Travel and return
rates and both mortality rates are positive. One location has positive transmission and the
other has zero transmission. A separate stationary home-only state, with nonzero diagonal
travel rates, tests the no-travel formula. The home-only state `(S,I,R) = (2,1,3)` tests the
three regional compartment equations; `(2,1,−3)` tests the infected equation with a zero
denominator.

Source: A. Isdory, E. W. Mureithi and D. J. T. Sumpter, "The impact of human mobility on HIV
transmission in Kenya", PLoS ONE 10 (2015), e0142805, Eqs. (1)–(8) and Theorem 1,
https://doi.org/10.1371/journal.pone.0142805.
-/

namespace DomainsTest.Biology.VisitAndReturnSIR

open Matrix WantedExt.Biology.VisitAndReturnSIRWanted

private def susceptibleState : Fin 2 × Fin 2 → ℝ :=
  fun (i, j) => if i = j then 2 else 1

private def transmission : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0

private def travelRates : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then 5 else 1

private theorem susceptible_stationary :
    susceptibleRHS (fun _ => 3) transmission travelRates 1 1 susceptibleState 0 0 = 0 := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [susceptibleRHS, newInfections, travel, susceptibleState, travelRates,
      Fin.sum_univ_two]

private theorem twoRegionFacts :
    let F := infectionMatrix transmission susceptibleState
    let V := transitionMatrix travelRates 1 1 1 1
    HasFDerivAt (fun I => infectedRHS transmission travelRates 1 1 1 1 susceptibleState I 0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (F - V))) 0 ∧
    (∀ i j k, infectionBlock transmission susceptibleState i j k =
      transmission i * susceptibleState (i, j) / ∑ q, susceptibleState (i, q)) ∧
    (∀ i, (infectionBlock transmission susceptibleState i).rank ≤ 1 ∧
      ((∃ j, transmission i * susceptibleState (i, j) ≠ 0) →
        (infectionBlock transmission susceptibleState i).rank = 1)) ∧
    (∀ p q, 0 ≤ F p q) ∧
    (∀ p, ∑ q, V q p = 1 + 1 + 1) ∧
    V.IsNonsingularMMatrix ∧ IsUnit V ∧ (∀ p q, 0 ≤ V⁻¹ p q) ∧
    reproductionNumber transmission susceptibleState travelRates 1 1 1 1 =
      (spectralRadius ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ))).toReal ∧
    (∀ β₀ : ℝ, (∀ i, transmission i = β₀) → (∀ i j, i ≠ j → travelRates i j = 0) → (1 : ℝ) = 0 →
      reproductionNumber transmission susceptibleState travelRates 1 1 1 1 = β₀ / (1 + 1 + 1)) ∧
    (∀ (β₀ : ℝ) (s i z : Fin 2 → ℝ),
      susceptibleRHS (fun _ => 3) (fun _ => β₀) 0 0 1 (atHome s) (atHome i) (atHome z) =
        atHome (fun a => 3 - β₀ * s a * (i a / (s a + i a + z a)) - 1 * s a) ∧
      infectedRHS (fun _ => β₀) 0 0 1 1 1 (atHome s) (atHome i) (atHome z) =
        atHome (fun a => β₀ * s a * (i a / (s a + i a + z a)) -
          1 * i a - (1 + 1) * i a) ∧
      removedRHS 0 0 1 1 1 (atHome i) (atHome z) =
        atHome (fun a => 1 * i a - (1 + 1) * z a)) :=
  visitAndReturn_reproductionNumber (Fin 2) (fun _ => 3) transmission travelRates 1 1 1 1
    susceptibleState (by intro i; norm_num)
    (by intro i; fin_cases i <;> norm_num [transmission])
    (by intro i j; unfold travelRates; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rintro ⟨i, j⟩; dsimp [susceptibleState]; split_ifs <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [susceptibleState, Fin.sum_univ_two])
    susceptible_stationary

/-- The infected derivative includes both travel directions at the stationary two-region state. -/
theorem two_region_linearization :
    HasFDerivAt (fun I => infectedRHS transmission travelRates 1 1 1 1 susceptibleState I 0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (infectionMatrix transmission susceptibleState - transitionMatrix travelRates 1 1 1 1)))
      0 := twoRegionFacts.1

/-- The positive-transmission block has rank one; zero transmission gives a zero block. -/
theorem two_region_block_ranks :
    (infectionBlock transmission susceptibleState 0).rank = 1 ∧
    (infectionBlock transmission susceptibleState 1).rank = 0 := by
  refine ⟨(twoRegionFacts.2.2.1 0).2 ⟨0, by norm_num [transmission, susceptibleState]⟩, ?_⟩
  have hz : infectionBlock transmission susceptibleState 1 = 0 := by
    ext j k
    simp [infectionBlock, transmission, Matrix.vecMulVec]
  rw [hz, Matrix.rank_zero]

/-- Infection columns agree and the full infection matrix is nonnegative. -/
theorem two_region_infection_entries :
    infectionBlock transmission susceptibleState 0 0 1 = 4 / 3 ∧
    infectionBlock transmission susceptibleState 0 1 0 = 2 / 3 ∧
    (∀ p q, 0 ≤ infectionMatrix transmission susceptibleState p q) := by
  refine ⟨?_, ?_, twoRegionFacts.2.2.2.1⟩
  · rw [twoRegionFacts.2.1]
    norm_num [transmission, susceptibleState, Fin.sum_univ_two]
  · rw [twoRegionFacts.2.1]
    norm_num [transmission, susceptibleState, Fin.sum_univ_two]

/-- Each transition column sums to three and the transition matrix has a nonnegative inverse. -/
theorem two_region_transition :
    (∀ p, ∑ q, transitionMatrix travelRates 1 1 1 1 q p = 3) ∧
    (transitionMatrix travelRates 1 1 1 1).IsNonsingularMMatrix ∧
    IsUnit (transitionMatrix travelRates 1 1 1 1) ∧
    (∀ p q, 0 ≤ (transitionMatrix travelRates 1 1 1 1)⁻¹ p q) := by
  obtain ⟨_, _, _, _, hc, hm, hu, hi, _⟩ := twoRegionFacts
  exact ⟨by intro p; convert hc p using 1; norm_num, hm, hu, hi⟩

/-- Both departure and return entries are negative, with removal on the diagonal. -/
theorem two_region_travel_entries :
    transitionMatrix travelRates 1 1 1 1 (1, 0) (0, 0) = -1 ∧
    transitionMatrix travelRates 1 1 1 1 (0, 0) (1, 0) = -1 ∧
    transitionMatrix travelRates 1 1 1 1 (0, 0) (0, 0) = 4 ∧
    transitionMatrix travelRates 1 1 1 1 (1, 0) (1, 0) = 4 := by
  norm_num [transitionMatrix, travelRates, Fin.sum_univ_two]

/-- The reproduction number with travel is the spectral radius of the next-generation matrix. -/
theorem two_region_reproductionNumber :
    reproductionNumber transmission susceptibleState travelRates 1 1 1 1 =
      (spectralRadius ℂ ((infectionMatrix transmission susceptibleState *
        (transitionMatrix travelRates 1 1 1 1)⁻¹).map (algebraMap ℝ ℂ))).toReal :=
  twoRegionFacts.2.2.2.2.2.2.2.2.1

private def diagonalTravel : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 5 else 0

private theorem home_stationary :
    susceptibleRHS (fun _ => 2) (fun _ => 6) diagonalTravel 0 1
      (atHome (fun _ : Fin 2 => 2)) 0 0 = 0 := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [susceptibleRHS, newInfections, travel, atHome, diagonalTravel,
      Fin.sum_univ_two]

/-- Only off-diagonal travel matters: diagonal rates of five still give `R₀ = 6 / 3 = 2`. -/
theorem no_travel_reproductionNumber :
    reproductionNumber (fun _ => 6) (atHome (fun _ : Fin 2 => 2)) diagonalTravel 0 1 1 1 = 2 := by
  have hf := visitAndReturn_reproductionNumber (Fin 2) (fun _ => 2) (fun _ => 6)
    diagonalTravel 0 1 1 1
    (atHome (fun _ => 2)) (by intro i; norm_num) (by intro i; norm_num)
    (by intro i j; unfold diagonalTravel; split_ifs <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rintro ⟨i, j⟩; dsimp [atHome]; split_ifs <;> norm_num)
    (by intro i; fin_cases i <;> norm_num [atHome, Fin.sum_univ_two]) home_stationary
  have h := hf.2.2.2.2.2.2.2.2.2.1 6 (by intro i; rfl)
    (by intro i j hij; simp [diagonalTravel, hij]) rfl
  norm_num at h
  exact h

/-- Home-only populations `(S,I,R) = (2,1,3)` include disease mortality in the removed class. -/
theorem home_compartment_values :
    susceptibleRHS (fun _ => 3) (fun _ => 6) 0 0 1
      (atHome (fun _ : Fin 2 => 2)) (atHome (fun _ => 1)) (atHome (fun _ => 3)) =
        atHome (fun _ => -1) ∧
    infectedRHS (fun _ => 6) 0 0 1 1 1
      (atHome (fun _ : Fin 2 => 2)) (atHome (fun _ => 1)) (atHome (fun _ => 3)) =
        atHome (fun _ => -1) ∧
    removedRHS 0 0 1 1 1 (atHome (fun _ : Fin 2 => 1)) (atHome (fun _ => 3)) =
        atHome (fun _ => -5) := by
  have h := twoRegionFacts.2.2.2.2.2.2.2.2.2.2 6 (fun _ => 2) (fun _ => 1) (fun _ => 3)
  norm_num at h
  exact h

/-- The home-only identities also allow a zero denominator with nonzero signed populations. -/
theorem home_zero_denominator :
    infectedRHS (fun _ => 6) 0 0 1 1 1
      (atHome (fun _ : Fin 2 => 2)) (atHome (fun _ => 1)) (atHome (fun _ => -3)) =
        atHome (fun _ => -3) := by
  have h := twoRegionFacts.2.2.2.2.2.2.2.2.2.2 6 (fun _ => 2) (fun _ => 1) (fun _ => -3)
  norm_num at h
  exact h.2.1

end DomainsTest.Biology.VisitAndReturnSIR
