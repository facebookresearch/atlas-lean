/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjects
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Labels, vertices, and Hom properties

A simplicial category in the fibre `FixedObjects O` has its object type identified with `O`. Label
and vertex maps are inverse, and a fixed-label enriched functor preserves these labels and has a
bijective object function. A morphism property of simplicial sets invariant under isomorphisms can
be checked either on label-indexed Hom maps or on all carrier-object Hom maps.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u}

/--
For `C : FixedObjects O` and an object `a : C.val`, its label in `O` under the fibre identification.
-/
def label (C : FixedObjects O) (a : C.val) : O := (eqToHom C.property) a

/--
For an object `a : C.val`, the vertex with label `label C a` is `a`.
-/
@[simp]
theorem vertex_label (C : FixedObjects O) (a : C.val) : vertex C (label C a) = a := by
  have h : eqToHom C.property ≫ eqToHom C.property.symm =
      𝟙 (forgetObjects.obj C.val) := by simp
  exact congrArg (fun k => k a) h

/--
For a label `x : O`, the label of `vertex C x` is `x`.
-/
@[simp]
theorem label_vertex (C : FixedObjects O) (x : O) : label C (vertex C x) = x := by
  have h : eqToHom C.property.symm ≫ eqToHom C.property = 𝟙 O := by simp
  exact congrArg (fun k => k x) h

/--
For `C : FixedObjects O`, the equivalence from labels in `O` to objects of `C.val`, given by `vertex
C`.
-/
def verticesEquiv (C : FixedObjects O) : O ≃ C.val where
  toFun := vertex C
  invFun := label C
  left_inv := label_vertex C
  right_inv := vertex_label C

/--
For a fixed-label enriched functor `F : C ⟶ D` and object `a : C.val`, the label of `F.val.obj a`
equals the label of `a`.
-/
theorem map_label {C D : FixedObjects O} (F : C ⟶ D) (a : C.val) :
    label D (F.val.obj a) = label C a := by
  have h := congrArg (label D) (map_vertex F (label C a))
  simpa only [vertex_label, label_vertex] using h

/--
For a fixed-label enriched functor `F : C ⟶ D`, its object function is bijective.
-/
theorem objects_bijective {C D : FixedObjects O} (F : C ⟶ D) :
    Function.Bijective F.val.obj := by
  constructor
  · intro a b h
    apply (verticesEquiv C).symm.injective
    change label C a = label C b
    exact (map_label F a).symm.trans ((congrArg (label D) h).trans (map_label F b))
  · intro b
    refine ⟨vertex C (label D b), ?_⟩
    exact (map_vertex F (label D b)).trans (vertex_label D b)

/--
For a morphism property `P` of simplicial sets respecting isomorphisms, a fixed-label enriched
functor `F`, and labels `x y`, `P` holds for `homMap F x y` if and only if it holds for the carrier
Hom map at those vertices.
-/
theorem homMap_property_iff (P : MorphismProperty SSet.{u}) [P.RespectsIso]
    {C D : FixedObjects O} (F : C ⟶ D) (x y : O) :
    P (homMap F x y) ↔ P (F.val.map (vertex C x) (vertex C y)) :=
  P.cancel_right_of_respectsIso (F.val.map (vertex C x) (vertex C y))
    (eqToHom (by rw [map_vertex F x, map_vertex F y]))

/--
For a morphism property `P` of simplicial sets respecting isomorphisms and a fixed-label enriched
functor `F`, all label-indexed Hom maps satisfy `P` if and only if all carrier-object Hom maps
satisfy `P`.
-/
theorem all_homMap_property_iff (P : MorphismProperty SSet.{u}) [P.RespectsIso]
    {C D : FixedObjects O} (F : C ⟶ D) :
    (∀ x y : O, P (homMap F x y)) ↔ ∀ a b : C.val, P (F.val.map a b) := by
  constructor
  · intro h a b
    obtain ⟨x, hx⟩ := (verticesEquiv C).surjective a
    obtain ⟨y, hy⟩ := (verticesEquiv C).surjective b
    subst a
    subst b
    exact (homMap_property_iff P F x y).mp (h x y)
  · intro h x y
    exact (homMap_property_iff P F x y).mpr (h (vertex C x) (vertex C y))

end CategoryTheory.SimplicialEnrichment.FixedObjects
