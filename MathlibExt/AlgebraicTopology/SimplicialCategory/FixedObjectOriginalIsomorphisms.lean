/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectVertexMaps
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# The fixed-fiber inclusion reflects isomorphisms

The inverse preserves each label by the same
inverse triangle and the fixed-map vertex equation. Both
functors are retained literally in the fixed fiber.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects
variable {O : Type u} {C D : FixedObjects O}

/-- If F.val is invertible, its inverse sends vertex D o to vertex C o. -/
theorem originalInverse_vertex (F : C ⟶ D) [IsIso F.val] (o : O) :
    (inv F.val).obj (vertex D o) = vertex C o := by
  have h := congrArg (fun G : C.val ⟶ C.val => G.obj (vertex C o)) (IsIso.hom_inv_id F.val)
  exact (congrArg (inv F.val).obj (map_vertex F o)).symm.trans h

/-- If F.val is invertible, its enriched inverse defines a fixed-label map from D to C. -/
def originalInverse (F : C ⟶ D) [IsIso F.val] : D ⟶ C :=
  ofVertexEquation (inv F.val) (originalInverse_vertex F)

/-- A fixed-label map with invertible carrier functor induces an isomorphism C ≅ D with
forward map F and inverse induced by inv F.val. -/
def originalIso (F : C ⟶ D) [IsIso F.val] : C ≅ D where
  hom := F
  inv := originalInverse F
  hom_inv_id := Functor.Fiber.hom_ext (IsIso.hom_inv_id F.val)
  inv_hom_id := Functor.Fiber.hom_ext (IsIso.inv_hom_id F.val)

/-- A fixed-label morphism is an isomorphism whenever its carrier functor is an
isomorphism. -/
theorem isIso_of_original_isIso (F : C ⟶ D) [IsIso F.val] : IsIso F := (originalIso F).isIso_hom

/-- The inclusion of FixedObjects O into Carrier reflects isomorphisms. -/
instance originalInclusion_reflectsIsomorphisms :
    (Functor.Fiber.fiberInclusion : FixedObjects O ⥤ Carrier.{u}).ReflectsIsomorphisms where
  reflects F h := by
    let _ : IsIso F.val := h
    exact isIso_of_original_isIso F

end CategoryTheory.SimplicialEnrichment.FixedObjects
