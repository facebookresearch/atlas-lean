/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Simplicial categories labelled by a fixed object type

For `O : Type u`, take the fibre of the object-forgetting functor from simplicial categories to
`Type u`. Its objects are simplicial categories whose object type is identified with `O`, and its
morphisms preserve those labels. Evaluate Hom simplicial sets at labelled vertices and transport
enriched functor Hom maps along the endpoint equalities.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment

/--
The functor from simplicial categories to their object types, taking enriched functors to their
object functions.
-/
def forgetObjects : Carrier.{u} ⥤ Type u where
  obj C := C
  map F := ↾F.obj

/--
For `O : Type u`, the fibre of the object-forgetting functor over `O`, with label-preserving
enriched morphisms.
-/
abbrev FixedObjects (O : Type u) := Functor.Fiber forgetObjects O

namespace FixedObjects

variable {O : Type u}

/--
For `C : FixedObjects O` and label `x : O`, the corresponding object of `C.val`.
-/
def vertex (C : FixedObjects O) (x : O) : C.val :=
  (eqToHom C.property.symm) x

/--
For `O : Type u` equipped with a simplicial enrichment, bundle it as an object of `FixedObjects O`.
-/
def of (O : Type u) [EnrichedCategory SSet.{u} O] : FixedObjects O :=
  ⟨SimplicialEnrichment.of O, rfl⟩

/--
For a simplicial enrichment on `O` and label `x : O`, the vertex of `of O` labelled by `x` is `x`.
-/
@[simp]
theorem vertex_of (O : Type u) [EnrichedCategory SSet.{u} O] (x : O) :
    vertex (of O) x = x := rfl

/--
For a morphism `F : C ⟶ D` in the fibre and label `x : O`, its object function sends `vertex C x` to
`vertex D x`.
-/
theorem map_vertex {C D : FixedObjects O} (F : C ⟶ D) (x : O) :
    F.val.obj (vertex C x) = vertex D x := by
  have : forgetObjects.IsHomLift (𝟙 O) F.val := F.property
  have h : forgetObjects.map F.val = eqToHom C.property ≫ eqToHom D.property.symm := by
    simpa only [Category.id_comp] using IsHomLift.fac' forgetObjects (𝟙 O) F.val
  have hc : eqToHom C.property.symm ≫ forgetObjects.map F.val =
      eqToHom D.property.symm := by
    rw [h, ← Category.assoc, eqToHom_trans]
    simp
  change (eqToHom C.property.symm ≫ forgetObjects.map F.val) x =
    (eqToHom D.property.symm) x
  exact congrArg (fun k => k x) hc

/--
For `C : FixedObjects O` and labels `x y : O`, the Hom simplicial set between `vertex C x` and
`vertex C y`.
-/
abbrev hom (C : FixedObjects O) (x y : O) : SSet.{u} :=
  vertex C x ⟶[SSet.{u}] vertex C y

/--
For a fibre morphism `F : C ⟶ D` and labels `x y : O`, its enriched Hom map transported along the
two vertex-preservation equalities.
-/
def homMap {C D : FixedObjects O} (F : C ⟶ D) (x y : O) :
    hom C x y ⟶ hom D x y :=
  F.val.map (vertex C x) (vertex C y) ≫
    eqToHom (by change _ = (vertex D x ⟶[SSet.{u}] vertex D y)
                rw [map_vertex F x, map_vertex F y])

private theorem map_eqToHom {C D : Carrier.{u}} (F : C ⟶ D)
    {x y x' y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy] : (x ⟶[SSet.{u}] y) = (x' ⟶[SSet.{u}] y')) ≫
        F.map x' y' =
      F.map x y ≫ eqToHom (by rw [hx, hy]) := by
  cases hx
  cases hy
  simp

/--
For `C : FixedObjects O` and labels `x y : O`, the Hom map of the identity fibre morphism is the
identity of `hom C x y`.
-/
@[simp]
theorem homMap_id (C : FixedObjects O) (x y : O) :
    homMap (𝟙 C) x y = 𝟙 (hom C x y) := by
  change 𝟙 _ ≫ eqToHom _ = 𝟙 _
  simp

/--
For fibre morphisms `F : C ⟶ D` and `G : D ⟶ E`, Hom evaluation sends `F ≫ G` to `homMap F x y ≫
homMap G x y`.
-/
@[simp]
theorem homMap_comp {C D E : FixedObjects O} (F : C ⟶ D) (G : D ⟶ E)
    (x y : O) : homMap (F ≫ G) x y = homMap F x y ≫ homMap G x y := by
  have ht := map_eqToHom G.val (map_vertex F x) (map_vertex F y)
  have hc := congrArg (fun k => k ≫
    eqToHom (by rw [map_vertex G x, map_vertex G y])) ht
  have h := congrArg (fun k => F.val.map (vertex C x) (vertex C y) ≫ k) hc
  change (F.val.map (vertex C x) (vertex C y) ≫
      G.val.map (F.val.obj (vertex C x)) (F.val.obj (vertex C y))) ≫ eqToHom _ =
    (F.val.map (vertex C x) (vertex C y) ≫ eqToHom _) ≫
      G.val.map (vertex D x) (vertex D y) ≫ eqToHom _
  simpa only [Category.assoc, eqToHom_trans] using h.symm

/--
For labels `x y : O`, the functor from `FixedObjects O` to simplicial sets taking an enrichment to
its Hom object at those vertices.
-/
def evaluation (x y : O) : FixedObjects O ⥤ SSet.{u} where
  obj C := hom C x y
  map F := homMap F x y
  map_id C := homMap_id C x y
  map_comp F G := homMap_comp F G x y

end FixedObjects
end CategoryTheory.SimplicialEnrichment
