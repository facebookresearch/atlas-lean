/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.PolyhedralConeExtremeRay
import MathlibExt.Combinatorics.HPolyhedronRecessionCone
import Mathlib.Tactic.NormNum

/-!
# Tests for the rank criterion for extreme rays of polyhedral cones

With `A` the identity matrix, `polyhedralCone A` is the nonnegative orthant. On the half-line
`ℝ¹≥0` the point `1` spans an extreme ray (no row is active, and `0 = 1 - 1`); in the quadrant
`ℝ²≥0` the point `(1, 1)` does not (no row is active, and `0 ≠ 2 - 1`). As a set, `polyhedralCone A`
is the H-polyhedral cone of `-A`.
-/

namespace MathlibExtTest.Geometry.Convex.PolyhedralConeExtremeRay

open MetaMathlibExt
open scoped Matrix

/-- A matrix with no rows has rank `0`. -/
private theorem rank_of_isEmpty {κ D : Type*} [Fintype κ] [IsEmpty κ] [Fintype D]
    (B : Matrix κ D ℝ) : B.rank = 0 :=
  Nat.le_zero.mp ((Matrix.rank_le_card_height B).trans_eq Fintype.card_eq_zero)

example : (PointedCone.hull ℝ {(fun _ => 1 : Fin 1 → ℝ)}).IsFaceOf
    (polyhedralCone (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have : IsEmpty {i : Fin 1 // ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ => 1) i = 0} :=
    ⟨fun ⟨i, hi⟩ => by simp at hi⟩
  refine (hull_singleton_isFaceOf_polyhedralCone_iff_rank _ (by simp [Matrix.rank_one]) ?_ ?_).mpr
    ?_
  · intro i
    simp
  · intro h
    simpa using congrFun h 0
  · rw [rank_of_isEmpty]
    simp

example : ¬ (PointedCone.hull ℝ {(fun _ => 1 : Fin 2 → ℝ)}).IsFaceOf
    (polyhedralCone (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have : IsEmpty {i : Fin 2 // ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ fun _ => 1) i = 0} :=
    ⟨fun ⟨i, hi⟩ => by simp at hi⟩
  intro h
  have hr := (hull_singleton_isFaceOf_polyhedralCone_iff_rank _ (by simp [Matrix.rank_one])
    (fun i => by simp) (fun h0 => by simpa using congrFun h0 0)).mp h
  rw [rank_of_isEmpty] at hr
  simp at hr

/-- `P(A)` is the H-polyhedral cone `{x | -A x ≤ 0}` of `-A`. -/
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (polyhedralCone A : Set (Fin n → ℝ)) =
      MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.polyhedralCone (-A) := by
  ext x
  change (∀ i, 0 ≤ (A *ᵥ x) i) ↔ (-A) *ᵥ x ≤ 0
  rw [Matrix.neg_mulVec, Pi.le_def]
  simp only [Pi.neg_apply, Pi.zero_apply, neg_nonpos]

end MathlibExtTest.Geometry.Convex.PolyhedralConeExtremeRay
