/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds
import Mathlib.Tactic.NormNum

/-!
# Tests for high-dimensional diameter pairs

The asymptotic theorem gives upper and existence lower bounds in dimensions four and five,
with positive tolerance `1 / 8` and positive lower coefficient `1 / 4`, and in dimension six,
with positive tolerance `1 / 12` and positive lower coefficient `1 / 2`.
-/

@[expose] public section

namespace
  MathlibExtTest.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds

open Filter MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

example : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 4)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 4))) = 1 →
      (unitPairCount A : ℝ) ≤ (3 / 4 : ℝ) * n ^ 2) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin 4)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 4))) = 1 ∧
      (1 / 4 : ℝ) * n ^ 2 ≤ unitPairCount A := by
  have h := highDimDiameterPairsAsymptotic_holds 4 (by norm_num) (1 / 8) (by norm_num)
  norm_num at h
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro n hn
  exact hN n ((le_max_left _ _).trans hn)

example : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 5)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 5))) = 1 →
      (unitPairCount A : ℝ) ≤ (3 / 4 : ℝ) * n ^ 2) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin 5)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 5))) = 1 ∧
      (1 / 4 : ℝ) * n ^ 2 ≤ unitPairCount A := by
  have h := highDimDiameterPairsAsymptotic_holds 5 (by norm_num) (1 / 8) (by norm_num)
  norm_num at h
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro n hn
  exact hN n ((le_max_left _ _).trans hn)

example : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 6)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 6))) = 1 →
      (unitPairCount A : ℝ) ≤ (5 / 6 : ℝ) * n ^ 2) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin 6)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 6))) = 1 ∧
      (1 / 2 : ℝ) * n ^ 2 ≤ unitPairCount A := by
  have h := highDimDiameterPairsAsymptotic_holds 6 (by norm_num) (1 / 12) (by norm_num)
  norm_num at h
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro n hn
  exact hN n ((le_max_left _ _).trans hn)

end MathlibExtTest.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds
