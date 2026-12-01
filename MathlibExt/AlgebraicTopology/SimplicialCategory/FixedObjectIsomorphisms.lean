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
# Isomorphisms in fixed-object enrichments

The inclusion from simplicial enrichments on a fixed object type to small simplicial categories
reflects isomorphisms. If the underlying enriched functor of a fixed-object map is invertible, its
inverse also fixes the object labels and defines the inverse in the fixed-object category.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects
variable {O : Type u} {C D : FixedObjects O}

/-- For a map `F : C ⟶ D` of fixed-object enrichments with invertible underlying enriched functor
`F.val`, its inverse sends `vertex D o` to `vertex C o` for every label `o`. -/
theorem fixedInverse_vertex (F : C ⟶ D) [IsIso F.val] (o : O) :
    (inv F.val).obj (vertex D o) = vertex C o := by
  have h := congrArg (fun G : C.val ⟶ C.val => G.obj (vertex C o)) (IsIso.hom_inv_id F.val)
  exact (congrArg (inv F.val).obj (map_vertex F o)).symm.trans h

/-- For a fixed-object map `F : C ⟶ D` with invertible underlying enriched functor, the
fixed-object inverse `D ⟶ C` induced by `inv F.val`. -/
def fixedInverse (F : C ⟶ D) [IsIso F.val] : D ⟶ C :=
  ofVertexEquation (inv F.val) (fixedInverse_vertex F)

/-- For a fixed-object map `F : C ⟶ D` with invertible underlying enriched functor, the
isomorphism `C ≅ D` with forward map `F` and inverse induced by `inv F.val`. -/
def fixedIso (F : C ⟶ D) [IsIso F.val] : C ≅ D where
  hom := F
  inv := fixedInverse F
  hom_inv_id := Functor.Fiber.hom_ext (IsIso.hom_inv_id F.val)
  inv_hom_id := Functor.Fiber.hom_ext (IsIso.inv_hom_id F.val)

/-- A map of fixed-object enrichments is an isomorphism whenever its underlying enriched functor
is an isomorphism. -/
theorem isIso_of_val_isIso (F : C ⟶ D) [IsIso F.val] : IsIso F := (fixedIso F).isIso_hom

/-- For any object type `O`, the inclusion of fixed-object simplicial enrichments on `O` into
small simplicial categories reflects isomorphisms. -/
instance inclusion_reflectsIsomorphisms :
    (Functor.Fiber.fiberInclusion : FixedObjects O ⥤ Carrier.{u}).ReflectsIsomorphisms where
  reflects F h := by
    let _ : IsIso F.val := h
    exact isIso_of_val_isIso F

end CategoryTheory.SimplicialEnrichment.FixedObjects
