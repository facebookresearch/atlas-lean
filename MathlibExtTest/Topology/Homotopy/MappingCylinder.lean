/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.MappingCylinder

/-!
# Mapping cylinder tests

Check the gluing at the upper end for noninjective maps, the slide on representatives, the
homeomorphism with the target image and the case of a cylinder with empty source.
-/

open MappingCylinder
open scoped unitInterval

namespace MathlibExtTest.MappingCylinder

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

example (x x' : X) (h : f x = f x') : cylinder f (x, 1) = cylinder f (x', 1) := by
  simp [h]

example (x : X) (s t : I) : deformation f (t, cylinder f (x, s)) =
    cylinder f (x, Set.Icc.convexComb s 1 t) := rfl

example (y : Y) (t : I) : deformation f (t, target f y) = target f y :=
  (deformation f).eq_fst t ⟨y, rfl⟩

noncomputable example : Y ≃ₜ Set.range (target f) :=
  (deformation_retracts_onto_target f).1.toHomeomorph

example [IsEmpty X] : Function.Bijective (target f) := by
  refine ⟨(deformation_retracts_onto_target f).1.injective, ?_⟩
  rintro ⟨⟨x, s⟩ | y⟩
  · exact isEmptyElim x
  · exact ⟨y, rfl⟩

end MathlibExtTest.MappingCylinder
