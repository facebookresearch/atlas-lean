/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DegreeProperties

/-! # Low-dimensional tests for sphere degree -/

open CategoryTheory AlgebraicTopology

-- A constant on the two-point sphere kills reduced degree-zero homology.
example (R : AddCommGrpCat.{0}) :
    let c : TopCat.sphere.{0} 0 ⟶ TopCat.sphere 0 :=
      TopCat.ofHom (ContinuousMap.const _ (ULift.up (northPt 0)))
    reducedSphereDegreeEndomorphism R 0 c = 0 := by
  intro c
  apply reducedSphereDegreeEndomorphism_of_not_surjective
  intro h
  obtain ⟨x, hx⟩ := h (ULift.up (southPt 0))
  exact northPt_ne_southPt 0 (congrArg ULift.down hx)

-- The sign for a fixed-point-free circle map is positive.
example (R : AddCommGrpCat.{0}) (f : TopCat.sphere.{0} 1 ⟶ TopCat.sphere 1)
    (h : ∀ x, f x ≠ x) : reducedSphereDegreeEndomorphism R 1 f = 𝟙 R := by
  simpa using reducedSphereDegreeEndomorphism_of_noFixedPoint R 1 f h

-- On the two-dimensional sphere the same hypothesis gives minus the identity.
example (R : AddCommGrpCat.{0}) (f : TopCat.sphere.{0} 2 ⟶ TopCat.sphere 2)
    (h : ∀ x, f x ≠ x) : reducedSphereDegreeEndomorphism R 2 f = -𝟙 R := by
  simpa using reducedSphereDegreeEndomorphism_of_noFixedPoint R 2 f h
