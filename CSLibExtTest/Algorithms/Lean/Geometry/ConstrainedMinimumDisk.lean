/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ConstrainedMinimumDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Clients for constrained minimum disks -/

namespace Cslib.Algorithms.Lean.Geometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

-- Zero-based indexing: the last point of a prefix of length i is p (i - 1).
private theorem prefix_step (p : ℕ → Plane) {i : ℕ} (hi : 2 ≤ i) {R : Finset Plane}
    (hR : R.card ≤ 1) {a : EnclosingDisk} (ha : a.IsMinimum ((Finset.range i).image p) R) :
    let Q := (Finset.range (i - 1)).image p
    (∃ b : EnclosingDisk, b.IsMinimum Q R) ∧
    ∀ {b : EnclosingDisk}, b.IsMinimum Q R → b.radius < dist (p (i - 1)) b.center →
      dist (p (i - 1)) a.center = a.radius ∧ a.IsMinimum Q (insert (p (i - 1)) R) ∧
        ∀ e : EnclosingDisk, e.IsMinimum Q (insert (p (i - 1)) R) → e = a := by
  have hQ := (Finset.nonempty_range_iff.mpr (show i - 1 ≠ 0 by omega)).image p
  have h := ha
  conv at h => lhs; rw [show i = (i - 1) + 1 by omega, Finset.range_add_one, Finset.image_insert]
  exact constrainedMinimumDisk_spec.2.2 hR hQ h

private def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem distance_sq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

private theorem dist_point_sq (x y a b : ℝ) :
    dist (point x y) (point a b) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  rw [distance_sq]
  rfl

private def oldDisk : EnclosingDisk := ⟨point 1 0, 1, zero_le_one⟩
private noncomputable def newDisk : EnclosingDisk := ⟨point 1 1, √2, Real.sqrt_nonneg _⟩

private theorem old_min : oldDisk.IsMinimum {point 2 0} {point 0 0} := by
  have h (x : ℝ) (hx : x = 0 ∨ x = 2) : dist (point x 0) oldDisk.center = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rcases hx with rfl | rfl <;> norm_num [oldDisk, dist_point_sq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [oldDisk] using (h 2 (Or.inr rfl)).le
  · simpa [oldDisk] using h 0 (Or.inl rfl)
  · intro d hd
    have h₁ := hd.1 (point 2 0) (Finset.mem_singleton_self _)
    have h₂ := hd.2 (point 0 0) (Finset.mem_singleton_self _)
    have hsep : dist (point 2 0) (point 0 0) = 2 := by
      apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
      norm_num [dist_point_sq]
    change 1 ≤ d.radius
    linarith [dist_triangle_right (point 2 0) (point 0 0) d.center]

private theorem new_min : newDisk.IsMinimum (insert (point 0 2) {point 2 0}) {point 0 0} := by
  have h (x y : ℝ) (hx : (x - 1) ^ 2 + (y - 1) ^ 2 = 2) :
      dist (point x y) newDisk.center = newDisk.radius := by
    apply (sq_eq_sq₀ dist_nonneg newDisk.radius_nonneg).mp
    simpa [newDisk, dist_point_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hx
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (h 0 2 (by norm_num)).le
    · obtain rfl := Finset.mem_singleton.mp hx
      exact (h 2 0 (by norm_num)).le
  · simpa using h 0 0 (by norm_num)
  · intro d hd
    have h₁ := hd.1 (point 0 2) (by simp)
    have h₂ := hd.1 (point 2 0) (by simp)
    have hdiam : dist (point 0 2) (point 2 0) ≤ 2 * d.radius := by
      linarith [dist_triangle_right (point 0 2) (point 2 0) d.center]
    have hs := (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) d.radius_nonneg)).mpr hdiam
    rw [dist_point_sq] at hs
    exact Real.sqrt_le_iff.mpr ⟨d.radius_nonneg, by linarith only [hs]⟩

-- All three points are on the new circle; in particular the inserted point can be promoted.
private theorem right_triangle_promotion :
    dist (point 0 2) oldDisk.center ^ 2 = 5 ∧ dist (point 2 0) newDisk.center = newDisk.radius ∧
    dist (point 0 2) newDisk.center = newDisk.radius ∧
    newDisk.IsMinimum {point 2 0} (insert (point 0 2) {point 0 0}) ∧
      ∀ d : EnclosingDisk, d.IsMinimum {point 2 0} (insert (point 0 2) {point 0 0}) →
        d = newDisk := by
  have hs : dist (point 0 2) oldDisk.center ^ 2 = 5 := by norm_num [oldDisk, dist_point_sq]
  have hout : oldDisk.radius < dist (point 0 2) oldDisk.center := by
    apply (sq_lt_sq₀ oldDisk.radius_nonneg dist_nonneg).mp
    rw [hs]
    norm_num [oldDisk]
  have hedge : dist (point 2 0) newDisk.center = newDisk.radius := by
    apply (sq_eq_sq₀ dist_nonneg newDisk.radius_nonneg).mp
    norm_num [newDisk, dist_point_sq]
  exact ⟨hs, hedge, (constrainedMinimumDisk_spec.2.2 (by simp) (Finset.singleton_nonempty _)
    new_min).2 old_min hout⟩

-- A repeated prefix point is already enclosed, so cannot satisfy the strict outside premise.
private theorem no_duplicate_trigger {Q R : Finset Plane} {x : Plane} {d : EnclosingDisk}
    (hd : d.IsMinimum Q R) (hx : x ∈ Q) : ¬ d.radius < dist x d.center :=
  (hd.1.1 x hx).not_gt

private theorem singleton_minimum (x : Plane) :
    let z : EnclosingDisk := ⟨x, 0, le_rfl⟩
    z.IsMinimum {x} ∅ ∧ ∀ d : EnclosingDisk, d.IsMinimum {x} ∅ → d = z := by
  let z : EnclosingDisk := ⟨x, 0, le_rfl⟩
  have hz : z.Feasible {x} ∅ := by simp [EnclosingDisk.Feasible, z]
  have hm : z.IsMinimum {x} ∅ := ⟨hz, fun d _ => d.radius_nonneg⟩
  have hu := constrainedMinimumDisk_spec.1 (Q := {x}) (R := ∅) (by simp) (by simp) ⟨z, hz⟩
  exact ⟨hm, fun _ hd => hu.unique hd hm⟩

private theorem empty_centers (x : Plane) :
    (⟨x, 0, le_rfl⟩ : EnclosingDisk).IsMinimum ∅ ∅ :=
  (constrainedMinimumDisk_spec.2.1 _).mpr rfl

-- No disk can contain both endpoints of a nontrivial diameter with its midpoint on the circle.
private theorem infeasible_origin :
    ¬ ∃ d : EnclosingDisk, d.Feasible {point (-1) 0, point 1 0} {point 0 0} := by
  rintro ⟨d, hd⟩
  have h₁ := (sq_le_sq₀ dist_nonneg d.radius_nonneg).mpr (hd.1 (point (-1) 0) (by simp))
  have h₂ := (sq_le_sq₀ dist_nonneg d.radius_nonneg).mpr (hd.1 (point 1 0) (by simp))
  have h₀ := congrArg (fun r : ℝ => r ^ 2) (hd.2 (point 0 0) (by simp))
  simp only [distance_sq, point, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ h₂ h₀
  linarith

end Cslib.Algorithms.Lean.Geometry
