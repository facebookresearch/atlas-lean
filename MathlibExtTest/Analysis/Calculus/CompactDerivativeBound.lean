/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.CompactDerivativeBound

open CompactDerivativeBound Set Metric Filter Bornology
open scoped Topology

private noncomputable def jump (x : ℝ) : ℝ := if x < 0 then -1 else 1
private lemma dJump (x : ℝ) (hx : x ≠ 0) : HasFDerivAt jump (0 : ℝ →L[ℝ] ℝ) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · apply (hasFDerivAt_const (-1 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht using (by simp [jump, show t < 0 from ht])
  · apply (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht using (by simp [jump, (show 0 < t from ht).not_gt])

-- A zero derivative near a singleton controls points outside the singleton as well.
example : ∃ r > (0 : ℝ), ∀ y : ℝ, dist y 1 ≤ r → jump y = 1 := by
  obtain ⟨r, hr, h⟩ := exists_uniform_radius (f := jump) (K := {1}) (U := ({0} : Set ℝ)ᶜ)
    isCompact_singleton isClosed_singleton.isOpen_compl (by simp)
    (fun x hx => (dJump x hx).differentiableAt) (M := 0)
    (fun x hx => by rw [(dJump x hx).fderiv]; simp)
  refine ⟨r, hr, fun y hy => ?_⟩
  have H := h 1 (mem_singleton 1) y hy
  rw [zero_mul] at H
  exact (dist_le_zero.mp H).trans (by norm_num [jump])

-- At the transition scale r = diam(K), the explicit constant for the identity is one.
example (x y : ℝ) (hx : x ∈ ({-1, 1} : Set ℝ)) (hy : y ∈ ({-1, 1} : Set ℝ)) :
    dist (id y) (id x) ≤ 1 * dist y x := by
  have H := dist_le_max_derivative_or_diameter (r := 2) (by norm_num) (subset_univ _)
    (f := (id : ℝ → ℝ)) (fun _ _ => differentiableAt_id) (M := 1)
    (fun _ _ => by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le)
    (by simp only [image_id]; exact (isCompact_singleton.insert (-1 : ℝ)).isBounded) hx hy
  norm_num [image_id, diam_pair, Real.dist_eq] at H ⊢

-- On a disconnected open domain, derivative bound zero can require a strictly larger constant.
example : ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ ({-1, 1} : Set ℝ), ∀ y ∈ ({-1, 1} : Set ℝ),
    ‖jump x - jump y‖ ≤ L * ‖x - y‖ := by
  have hK : ({-1, 1} : Set ℝ) ⊆ ({0} : Set ℝ)ᶜ := by
    intro x hx
    rcases (show x = -1 ∨ x = 1 by simpa using hx) with rfl | rfl <;> norm_num
  obtain ⟨L, -, H⟩ := exists_lipschitz_bound_on_compact isClosed_singleton.isOpen_compl
    (fun x hx => (dJump x hx).differentiableAt.differentiableWithinAt) (M := 0)
    (fun x hx => by rw [(dJump x hx).fderiv]; simp) (isCompact_singleton.insert (-1 : ℝ)) hK
  refine ⟨L, ?_, H⟩
  have h := H (-1) (by simp) 1 (by simp)
  norm_num [jump, Real.norm_eq_abs] at h
  linarith
