/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.GaussianRayClassAtThree

#print axioms MetaMathlibExt.gaussian_ray_class_field_at_three

-- This checks the size of the actual Gaussian ray class group, not just its residue model.
example : Nat.card MetaMathlibExt.gaussianThreeModulus.RayClassGroup = 2 := by
  obtain ⟨_, _, ⟨identify,_⟩, _, _, _, _, E, size, _⟩ :=
    MetaMathlibExt.gaussian_ray_class_field_at_three.{0, 0, 0}
  exact (Nat.card_congr identify.toEquiv).trans size
