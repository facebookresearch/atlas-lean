/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.AmbientLebesgueRadii
import Mathlib.Topology.Instances.Nat

/-! # Sharp radii and the difference between real balls and intrinsic natural-number balls -/

open Real Set Metric

namespace AmbientLebesgueRadiiTest

private theorem sep : Pairwise fun n m : ℕ ↦ (1 : ℝ) ≤ dist (n : ℝ) (m : ℝ) :=
  fun i j hij ↦ (Nat.pairwise_one_le_dist hij).trans_eq (Nat.dist_cast_real i j).symm

-- Unequal radii at alternating centers: equality at the minimum is admissible for open balls.
example (δ : ℝ) (hδ : 0 < δ) :
    let r (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 1 / 3
    (∀ n : ℕ, ∃ m : ℕ, ball (n : ℝ) δ ⊆ ball (m : ℝ) (r m)) ↔ δ ≤ 1 / 3 := by
  let r (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 1 / 3
  have hr (i : ℕ) : r i ∈ Ioc (0 : ℝ) 1 := by unfold r; split_ifs <;> norm_num
  change (∀ n : ℕ, ∃ m : ℕ, ball (n : ℝ) δ ⊆ ball (m : ℝ) (r m)) ↔ δ ≤ 1 / 3
  rw [ambient_ball_cover_radius_iff sep hr hδ]
  constructor
  · intro h; simpa [r] using h 1
  · intro h i; dsimp [r]; split_ifs <;> linarith

-- Intrinsically every cover of ℕ, even by arbitrary sets, has uniform radius one.
example {ι : Type*} (U : ι → Set ℕ) (hU : ∀ n, ∃ i, n ∈ U i) :
    ∀ n : ℕ, ∃ i, ball n (1 : ℝ) ⊆ U i := by
  intro n
  obtain ⟨i, hi⟩ := hU n
  refine ⟨i, fun m hm ↦ ?_⟩
  have he : m = n := by
    by_contra hn
    exact (Nat.pairwise_one_le_dist hn).not_gt (mem_ball.mp hm)
  simpa [he] using hi

-- The exercise requires failure at every positive ambient radius, however small.
example : ∃ n : ℕ, ∀ m : ℕ, ¬ ball ((n + 1 : ℕ) : ℝ) (1 / 1000) ⊆
    ball ((m + 1 : ℕ) : ℝ) (1 / ((m : ℝ) + 1)) :=
  shrinking_nat_balls_no_ambient_radius.2.2 _ (by norm_num)

-- The empty separated set satisfies the cover property vacuously, including for the empty cover.
example (C : Set (Set ℝ)) (h : ∀ U ∈ C, IsOpen U) :
    ∃ δ > 0, ∀ x ∈ (∅ : Set ℝ), ∃ U ∈ C, ball x δ ⊆ U := by
  have hs : (∅ : Set ℝ).Pairwise (fun x y ↦ (1 : ℝ) ≤ dist x y) := by simp
  exact (all_ambient_open_covers_have_radius_iff_finite zero_lt_one hs).2 finite_empty C h
    (empty_subset _)

-- Conversely a separated copy of the naturals cannot have the ambient property for every cover.
example : ¬ ∀ C : Set (Set ℝ), (∀ U ∈ C, IsOpen U) → range (Nat.cast : ℕ → ℝ) ⊆ ⋃₀ C →
    ∃ δ > 0, ∀ x ∈ range (Nat.cast : ℕ → ℝ), ∃ U ∈ C, ball x δ ⊆ U := by
  have hs : (range (Nat.cast : ℕ → ℝ)).Pairwise fun x y ↦ (1 : ℝ) ≤ dist x y := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact sep (fun he ↦ h (congrArg (Nat.cast : ℕ → ℝ) he))
  intro h
  exact (infinite_range_of_injective (Nat.cast_injective (R := ℝ)))
    ((all_ambient_open_covers_have_radius_iff_finite zero_lt_one hs).1 h)

end AmbientLebesgueRadiiTest
