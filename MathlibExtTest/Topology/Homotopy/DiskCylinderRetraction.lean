/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.DiskCylinderRetraction

/-!
# Tests of homotopy extension for the disk and its boundary
-/

open Metric Set ContinuousMap
open scoped unitInterval

namespace MathlibExtTest.DiskCylinderRetraction

-- A zero-dimensional characteristic disk has empty boundary; no nonzero vector is needed.
example : (Set.ofPred fun z : closedBall (0 : Fin 0 → ℝ) 1 ↦ ‖z.val‖ = 1) = ∅ := by
  ext z
  have hz : z.val = 0 := Subsingleton.elim _ _
  change (‖z.val‖ = 1) ↔ False
  rw [hz, norm_zero]
  exact iff_false_intro zero_ne_one

-- Recover the actual boundary values at opposite ends of a one-dimensional disk. The prescribed
-- homotopy starts at zero and moves the endpoints in opposite directions.
example : ∃ H : C(I × ↥(closedBall (0 : ℝ) 1), ℝ),
    (∀ z, H (0, z) = 0) ∧ ∀ t (z : closedBall (0 : ℝ) 1), ‖z.val‖ = 1 → H (t, z) = t.val * z.val := by
  let S := {z : closedBall (0 : ℝ) 1 | ‖z.val‖ = 1}
  let h : C(I × S, ℝ) := ⟨fun p ↦ p.1.val * p.2.val.val, by fun_prop⟩
  obtain ⟨H, h₀, hb⟩ := UnitBallCylinder.sphere_hasHomotopyExtensionProperty ℝ ℝ
    (ContinuousMap.const _ 0) h (by intro a; simp [h])
  exact ⟨H, h₀, fun t z hz ↦ hb t ⟨z, hz⟩⟩

-- The deformation of an n-cell cylinder ends with image exactly the bottom and side and fixes
-- them throughout, in the maximum-norm model used by the classical CW characteristic maps.
example (n : ℕ) :
    let D := ↥(closedBall (0 : Fin n → ℝ) 1)
    let B := {p : I × D | p.1 = 0 ∨ ‖p.2.val‖ = 1}
    ∃ (f : C(I × D, I × D)) (H : (ContinuousMap.id (I × D)).Homotopy f),
      range f = B ∧ ∀ t p, p ∈ B → H (t, p) = p := by
  dsimp only
  obtain ⟨r, hr, ⟨H⟩⟩ := UnitBallCylinder.exists_deformationRetraction (Fin n → ℝ)
  refine ⟨_, H.toHomotopy, ?_, fun t p hp ↦ H.eq_fst t hp⟩
  ext p
  constructor
  · rintro ⟨z, rfl⟩; exact (r z).2
  · intro hp; exact ⟨p, congrArg Subtype.val (hr ⟨p, hp⟩)⟩

end MathlibExtTest.DiskCylinderRetraction
