/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationStructure.HammingExchangeability.Blocks
import Mathlib.Tactic.NormNum

/-! # Finite calibration and edge-case fixtures -/

open Domains.Biology.PopulationStructure.HammingExchangeability
open MeasureTheory

private def threeRows : Domains.Biology.PopulationStructure.HammingExchangeability.Array 3 3 :=
  fun i j => decide (i = 2 ∨ (i = 1 ∧ j = 2))

-- The three distances are 1, 3 and 2; they are not divided by feature count.
example : distance threeRows 0 1 = 1 ∧ distance threeRows 0 2 = 3 ∧
    distance threeRows 1 2 = 2 := by
  unfold distance
  exact ⟨by exact_mod_cast (show hammingDist (threeRows 0) (threeRows 1) = 1 by decide),
    by exact_mod_cast (show hammingDist (threeRows 0) (threeRows 2) = 3 by decide),
    by exact_mod_cast (show hammingDist (threeRows 1) (threeRows 2) = 2 by decide)⟩

-- The unequal margins are 1, 1, and 2. Both kinds give two unordered mismatches.
example : center threeRows = 2 := by
  have h : margins threeRows = ![1, 1, 2] := by
    funext j
    fin_cases j <;> decide
  norm_num [center_eq_margins, h, Fin.sum_univ_three]

-- Exchanging sample rows cannot remove the variance of this one-marker example.
-- Padding by a monomorphic feature divides by two but does not rescale the distances.
example (σ : Permutations 4 2) : statistic (shuffle (oneMarker 1) σ) = 1 / 8 := by
  norm_num [oneMarker_statistic]

-- No feature or pair degrees of freedom are fabricated in empty cases.
example : statistic (fun (_ : Fin 1) (_ : Fin 3) => true) = 0 ∧
    statistic (fun (_ : Fin 5) (_ : Fin 0) => false) = 0 := by
  refine ⟨statistic_of_row_lt_two _ (by decide), ?_⟩
  simp [statistic]

-- There are two orders for each of the six unordered pairs of four rows.
example : Fintype.card (Edge 4) = 6 ∧ Fintype.card (Fin 2 ↪ Fin 4) = 12 := by
  norm_num [card_edge, Fintype.card_embedding_eq, Nat.descFactorial, Nat.choose]

-- One unordered distance cannot have nonzero empirical variance.
example (X : Domains.Biology.PopulationStructure.HammingExchangeability.Array 2 3) :
    statistic X = 0 := statistic_two_rows X

-- The two margins permit 4 and 6 choices independently, so their fiber has size 24.
example : Fintype.card {X : Domains.Biology.PopulationStructure.HammingExchangeability.Array 4 2 //
    margins X = ![1, 2]} = 24 := by
  norm_num [card_margin_fiber, Fin.prod_univ_two, Nat.choose]

-- A monomorphic column contributes no covariance. With c=2 the three distinct
-- covariance classes are not all equal, and only the interaction weight is positive.
example : (columnCovariance 4 0).diagonal = 0 ∧ (columnCovariance 4 4).disjoint = 0 ∧
    (columnCovariance 4 2).diagonal = 2 / 9 ∧ (columnCovariance 4 2).adjacent = -1 / 9 ∧
    (columnCovariance 4 2).disjoint = 2 / 9 ∧ vertexWeight 4 (columnCovariance 4 2) = 0 ∧
    interactionWeight (columnCovariance 4 2) = 2 / 3 := by
  norm_num [columnCovariance, pairProbability, patternProbability, vertexWeight, interactionWeight,
    Nat.choose]

-- For the alternative singleton count, the vertex component is positive, not the interaction.
example : vertexWeight 4 (columnCovariance 4 1) = 1 / 2 ∧
    interactionWeight (columnCovariance 4 1) = 0 := by
  norm_num [columnCovariance, pairProbability, patternProbability, vertexWeight, interactionWeight,
    Nat.choose]

private def repeated : Blocks 4 := ⟨1, fun _ => 2, fun _ i _ => decide (i = 0)⟩

-- Two identical columns kept in one block give twice the single-marker statistic, not the
-- single-marker value and not the value obtained by dividing by one block instead of two features.
example : blockStatistic repeated (fun _ => Equiv.refl _) = 1 / 2 := by
  let X := repeated.entries ⟨0, by decide⟩
  let Y := oneMarker 0
  have hd (i j : Fin 4) : distance X i j = 2 * distance Y i j := by
    simp [distance_eq_sum, X, Y, repeated, oneMarker, two_mul]
  have hc : center X = 2 * center Y := by
    unfold center pairMean
    simp_rw [hd, ← Finset.mul_sum]
    ring
  have h : statistic Y = 1 / 4 := by
    have he := oneMarker_statistic 0 (fun _ => Equiv.refl _)
    have hE : shuffle (oneMarker 0) (fun _ => Equiv.refl _) = Y := rfl
    simpa [hE] using he
  have hh (i j : Fin 4) : (distance X i j - center X) ^ 2 =
      4 * (distance Y i j - center Y) ^ 2 := by rw [hd, hc]; ring
  have he : blockStatistic repeated (fun _ => Equiv.refl _) = 2 * statistic Y := by
    unfold blockStatistic statistic
    change pairMean (fun i j => (∑ _b : Fin 1, (distance X i j - center X)) ^ 2) /
      (↑(Blocks.total repeated) : ℝ) = _
    have ht : Blocks.total repeated = 2 := by
      change (∑ _b : Fin 1, (2 : ℕ)) = 2
      simp
    rw [ht]
    simp only [Fin.sum_univ_one, hh]
    unfold pairMean
    rw [← Finset.mul_sum]
    norm_num
    ring
  rw [he, h]
  norm_num

-- Uniform CDF convergence to the zero law fails at the atom even with arbitrarily many features.
example (p : ℕ) : cdfGap (permutationLaw (oneMarker p)) (Measure.dirac 0) 0 = 1 :=
  oneMarker_cdfGap p
