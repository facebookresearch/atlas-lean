/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.TwoPunctures

/-! # Two punctures at distinct points, including on the circle -/

open AlgebraicTopology CategoryTheory ZeroObject Set

private noncomputable abbrev complement {m : ℕ} (v w : TopCat.sphere.{0} m) :=
  TopCat.of ({v, w}ᶜ : Set (TopCat.sphere m))

-- A pair of perpendicular unit vectors, not antipodes, on the circle.
private noncomputable def east : TopCat.sphere.{0} 1 :=
  ULift.up ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp⟩

noncomputable example : complement east (ULift.up (northPt 1)) ≃ₜ (TopCat.sphere.{0} 0 × ℝ) := by
  apply twicePuncturedSphereHomeomorph
  intro h
  have := congrArg (fun x : TopCat.sphere.{0} 1 => x.down.val (0 : Fin 2)) h
  norm_num [east, northPt, PiLp.single_apply] at this

-- The complement of two circle points has nontrivial reduced degree zero for nonzero G.
noncomputable example (G : AddCommGrpCat.{0}) (v w : TopCat.sphere.{0} 1) (h : v ≠ w) :
    reducedSingularHomology AddCommGrpCat G 0 (complement v w) ≅ G :=
  twicePuncturedSphereReducedHomologyIso G 0 0 v w h

-- In a twice-punctured two-sphere the nonzero degree shifts to one.
noncomputable example (G : AddCommGrpCat.{0}) (v w : TopCat.sphere.{0} 2) (h : v ≠ w) :
    reducedSingularHomology AddCommGrpCat G 1 (complement v w) ≅ G :=
  twicePuncturedSphereReducedHomologyIso G 1 1 v w h

noncomputable example (G : AddCommGrpCat.{0}) (v w : TopCat.sphere.{0} 2) (h : v ≠ w) :
    reducedSingularHomology AddCommGrpCat G 0 (complement v w) ≅ 0 :=
  twicePuncturedSphereReducedHomologyIso G 1 0 v w h
