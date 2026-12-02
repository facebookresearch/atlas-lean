/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.Connected

import Mathlib.Analysis.Convex.PathConnected

/-!
# Punctured balls and complements of closed balls are path-connected

In a real normed space of dimension at least `2`, a punctured ball `ball x r \ {x}` of positive
radius `r > 0` (for `r ≤ 0` it is empty) and the complement of a closed ball `closedBall x r` are
path-connected. For `r > 0` and `r ≥ 0` respectively, both are images of `sphere 0 1 ×ˢ I`, for an
interval `I ⊆ (0, ∞)`, under the polar-coordinates map `(u, s) ↦ x + s • u`, and the sphere is
path-connected (`isPathConnected_sphere`). For `r < 0` the closed ball is empty, so its
complement is the whole space, centre included.

## Main declarations

* `isPathConnected_ball_diff_singleton` and `isConnected_ball_diff_singleton`.
* `isPathConnected_compl_closedBall` and `isConnected_compl_closedBall`.

## References

* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

public section

open Metric Set

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem image_sphere_prod (x : G) {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    (fun p : G × ℝ => x + p.2 • p.1) '' (sphere (0 : G) 1 ×ˢ I) = {z | ‖z - x‖ ∈ I} := by
  ext z
  simp only [mem_image, mem_prod, mem_sphere_zero_iff_norm, Prod.exists]
  change _ ↔ ‖z - x‖ ∈ I
  constructor
  · rintro ⟨u, s, ⟨hu, hs⟩, rfl⟩
    rwa [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (hI hs).le]
  · intro hz
    have hpos : 0 < ‖z - x‖ := hI hz
    refine ⟨‖z - x‖⁻¹ • (z - x), ‖z - x‖, ⟨?_, hz⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]

private theorem isPathConnected_setOf_norm_sub_mem (h : 1 < Module.rank ℝ G) (x : G)
    {I : Set ℝ} (hI : I ⊆ Ioi 0) (hIc : IsPathConnected I) :
    IsPathConnected {z | ‖z - x‖ ∈ I} := by
  rw [← image_sphere_prod x hI]
  exact ((isPathConnected_sphere h 0 zero_le_one).prod hIc).image
    (continuous_const.add (continuous_snd.smul continuous_fst))

/-- In a real normed space of dimension at least `2`, a punctured ball `ball x r \ {x}` of positive
radius `r` is path-connected. -/
theorem isPathConnected_ball_diff_singleton (h : 1 < Module.rank ℝ G) (x : G) {r : ℝ}
    (hr : 0 < r) : IsPathConnected (ball x r \ {x}) := by
  have : ball x r \ {x} = {z | ‖z - x‖ ∈ Ioo 0 r} := by
    ext z
    simp [dist_eq_norm, sub_eq_zero, and_comm, norm_pos_iff]
  rw [this]
  exact isPathConnected_setOf_norm_sub_mem h x (fun s hs => hs.1)
    (Convex.isPathConnected (convex_Ioo 0 r) (nonempty_Ioo.2 hr))

/-- In a real normed space of dimension at least `2`, a punctured ball `ball x r \ {x}` of positive
radius `r` is connected. -/
theorem isConnected_ball_diff_singleton (h : 1 < Module.rank ℝ G) (x : G) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball x r \ {x}) :=
  (isPathConnected_ball_diff_singleton h x hr).isConnected

/-- In a real normed space of dimension at least `2`, the complement of a closed ball
`closedBall x r` is path-connected: for `r ≥ 0` it is `{z | r < ‖z - x‖}`, and for `r < 0` it is
the whole space. -/
theorem isPathConnected_compl_closedBall (h : 1 < Module.rank ℝ G) (x : G) (r : ℝ) :
    IsPathConnected (closedBall x r)ᶜ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr, compl_empty]
    have : Nontrivial G := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans h)
    exact isPathConnected_univ
  have : (closedBall x r)ᶜ = {z | ‖z - x‖ ∈ Ioi r} := by
    ext z
    simp [dist_eq_norm]
  rw [this]
  exact isPathConnected_setOf_norm_sub_mem h x (fun s hs => hr.trans_lt hs)
    (Convex.isPathConnected (convex_Ioi r) nonempty_Ioi)

/-- In a real normed space of dimension at least `2`, the complement of a closed ball
`closedBall x r` is connected: for `r ≥ 0` it is `{z | r < ‖z - x‖}`, and for `r < 0` it is the
whole space. -/
theorem isConnected_compl_closedBall (h : 1 < Module.rank ℝ G) (x : G) (r : ℝ) :
    IsConnected (closedBall x r)ᶜ :=
  (isPathConnected_compl_closedBall h x r).isConnected
