/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CrystallographicShared

/-!
# Tests for the shared crystallographic-group API

The identity isometry is the translation by `0`, a crystallographic group's two fields are its
discreteness and its translation lattice, and affine equivalence is reflexive via `φ = 1`.
-/

namespace MathlibExtTest.Geometry.CrystallographicShared

open MathlibExt.Geometry.CrystallographicShared

-- The identity of `E 2` is the translation by the zero vector.
example : IsTranslationBy (AffineIsometryEquiv.refl ℝ (E 2)) 0 := fun x => by simp

-- `E d` is `EuclideanSpace ℝ (Fin d)`, so its points have `d` real coordinates.
example (x : E 3) : ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x

-- The two fields of a crystallographic group.
example {d : ℕ} (G : Subgroup (EuclideanIsom d)) (h : IsCrystallographicGroup G) :
    IsDiscrete G ∧ ∃ v : Fin d → E d, LinearIndependent ℝ v ∧
      ∀ i, ∃ g : EuclideanIsom d, g ∈ G ∧ IsTranslationBy g (v i) :=
  ⟨h.discrete, h.cocompact⟩

-- Every group of isometries is affinely equivalent to itself, through `φ = 1`.
example {d : ℕ} (G : Subgroup (EuclideanIsom d)) : AffinelyEquivalent G G :=
  ⟨1, by simp⟩

end MathlibExtTest.Geometry.CrystallographicShared
