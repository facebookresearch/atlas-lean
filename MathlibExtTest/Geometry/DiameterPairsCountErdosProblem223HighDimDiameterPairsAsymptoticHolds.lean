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
with positive tolerance `1 / 12` and positive lower coefficient `1 / 2`. A direct computation of
`unitPairCount` on three collinear points checks that it counts ordered pairs at distance `1`.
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

/-- On the three collinear points `0`, `e / 2` and `e` of `ℝ⁴`, with `e` a unit coordinate vector,
only the endpoint pair is at distance `1`, and the count takes both orientations: it is `2`, not the
unordered `1` or the unfiltered ordered `6`. -/
example :
    let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    unitPairCount ({0, (1 / 2 : ℝ) • e, e} : Finset (EuclideanSpace ℝ (Fin 4))) = 2 := by
  intro e
  have he : ‖e‖ = 1 := by simp [e]
  have hd : ∀ a b : ℝ, dist (a • e) (b • e) = |a - b| := by
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hinj : ∀ a b : ℝ, a • e = b • e ↔ a = b := fun a b =>
    (smul_left_injective ℝ (ne_zero_of_norm_ne_zero (by rw [he]; norm_num))).eq_iff
  set g : ℝ → EuclideanSpace ℝ (Fin 4) := fun c => c • e with hg
  have hset : ({0, (1 / 2 : ℝ) • e, e} : Finset (EuclideanSpace ℝ (Fin 4))) =
      {g 0, g (1 / 2), g 1} := by simp [hg]
  have hgd : ∀ a b, dist (g a) (g b) = |a - b| := fun a b => hd a b
  have hgi : ∀ a b, g a = g b ↔ a = b := fun a b => hinj a b
  rw [hset]
  classical
  have h : (({g 0, g (1 / 2), g 1} : Finset (EuclideanSpace ℝ (Fin 4))).offDiag.filter
      (fun p => dist p.1 p.2 = 1)) = {(g 0, g 1), (g 1, g 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx | hx | hx, hy | hy | hy, hxy⟩, hdist⟩ <;> subst hx <;> subst hy <;>
        revert hdist hxy <;> norm_num [hgd, hgi]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [hgd, hgi]
  unfold unitPairCount
  rw [h, Finset.card_pair]
  norm_num [hgi]

end MathlibExtTest.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds
