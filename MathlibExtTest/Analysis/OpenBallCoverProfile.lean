/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.OpenBallCoverProfile

open Metric Set OpenBallCoverProfile

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- Two unequal open disks with radii one and two cannot cover a disk of radius three.
example (a u v : Plane) : ¬ ball a 3 ⊆ ⋃ i : Fin 2, ball (![u, v] i) (![1, 2] i) := by
  intro h
  have H := radius_pow_le_sum (r := ![1, 2]) (by norm_num : (0 : ℝ) < 3)
    (fun i => by fin_cases i <;> norm_num) h
  norm_num [Fin.sum_univ_two] at H

-- The bound is integral here; every point including the boundary is *strictly* covered.
example : ∃ C : Finset Plane, C.card ≤ 9 ∧ ∀ x : Plane, ‖x‖ ≤ 1 → ∃ c ∈ C, dist x c < 1 := by
  obtain ⟨C, -, hc, hcard⟩ := exists_strict_net (d := 2) (R := 1) (δ := 1) zero_le_one one_pos
  refine ⟨C, ?_, hc⟩
  norm_num at hcard
  exact_mod_cast hcard

-- At ratio one a single disk suffices at every center, and the optimal template cannot be empty.
example (a : Plane) : ∃ c : Fin 1 → Plane, ball a 2 ⊆ ⋃ i, ball (a + (2 : ℝ) • c i) 2 := by
  obtain ⟨k, c, h⟩ := exists_optimal_template 2 (δ := 1) one_pos
  obtain ⟨hc, hm⟩ := h a 2 (by norm_num)
  have hu : k ≤ 1 := hm 1 (fun _ => a) (fun _ hx => mem_iUnion.mpr ⟨0, by simpa using hx⟩)
  have hp : k ≠ 0 := by
    rintro rfl
    have := hc (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    simp at this
  have he : k = 1 := by omega
  subst k; exact ⟨c, by simpa using hc⟩
