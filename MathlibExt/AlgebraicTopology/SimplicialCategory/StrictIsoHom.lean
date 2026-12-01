/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory
import MathlibExt.AlgebraicTopology.SimplicialCategory.EnrichedHomEqualityTransport

/-!
# Hom isomorphisms of enriched isomorphisms

For an isomorphism `e : C ≅ D` of small simplicial categories, its forward and inverse enriched maps
induce an isomorphism from the Hom at `x,y` to the Hom at their forward images. The inverse uses the
Hom map of `e.inv` followed by the endpoint transports from its object round-trip equations.
-/

noncomputable section
universe u
open CategoryTheory

namespace CategoryTheory.SimplicialEnrichment

/-- For equal enriched functors `F = G` and objects `x,y`, the Hom map of `F` followed by
transport along their induced image-object equalities equals the Hom map of `G`. -/
theorem functorHom_congr {C D : Carrier.{u}} {F G : C ⟶ D} (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (congrArg₂ (fun a b : D => a ⟶[SSet.{u}] b)
      (congrArg (fun f : C ⟶ D => f.obj x) h) (congrArg (fun f : C ⟶ D => f.obj y) h)) =
      G.map x y :=
  EnrichedFunctor.homMap_transport_of_eq h x y

/-- For an enriched functor `F : C ⟶ D` and object equalities `hx : x = x′`, `hy : y = y′`, source
Hom transport followed by `F.map x′ y′` equals `F.map x y` followed by the Hom transport along
the image equalities. -/
theorem functorHom_source_congr {C D : Carrier.{u}} (F : C ⟶ D)
    {x x' y y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom (congrArg₂ (fun a b : D => a ⟶[SSet.{u}] b)
        (congrArg F.obj hx) (congrArg F.obj hy)) :=
  (EnrichedHomEqualityTransport.functor_map F hx hy).symm

/-- For an isomorphism `e : C ≅ D` of simplicial categories and object `x` of `C`, `e.inv.obj
(e.hom.obj x) = x`. -/
theorem strictIso_hom_inv_obj {C D : Carrier.{u}} (e : C ≅ D) (x : C) :
    e.inv.obj (e.hom.obj x) = x :=
  congrArg (fun f : C ⟶ C => f.obj x) e.hom_inv_id

/-- For an isomorphism `e : C ≅ D` of simplicial categories and object `x` of `D`, `e.hom.obj
(e.inv.obj x) = x`. -/
theorem strictIso_inv_hom_obj {C D : Carrier.{u}} (e : C ≅ D) (x : D) :
    e.hom.obj (e.inv.obj x) = x :=
  congrArg (fun f : D ⟶ D => f.obj x) e.inv_hom_id

/-- For an isomorphism `e : C ≅ D` and objects `x,y` of `C`, the Hom isomorphism with forward map
`e.hom.map x y` and inverse given by the Hom map of `e.inv` followed by endpoint transport
along its object round trips. -/
def isoHomIso {C D : Carrier.{u}} (e : C ≅ D) (x y : C) :
    (x ⟶[SSet.{u}] y) ≅ (e.hom.obj x ⟶[SSet.{u}] e.hom.obj y) where
  hom := e.hom.map x y
  inv := e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
    eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b)
      (strictIso_hom_inv_obj e x) (strictIso_hom_inv_obj e y))
  hom_inv_id := by
    have h := functorHom_congr e.hom_inv_id x y
    change (e.hom.map x y ≫ e.inv.map (e.hom.obj x) (e.hom.obj y)) ≫
      eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{u}] b)
        (strictIso_hom_inv_obj e x) (strictIso_hom_inv_obj e y)) = 𝟙 _ at h
    exact (Category.assoc _ _ _).symm.trans h
  inv_hom_id := by
    have h := functorHom_congr e.inv_hom_id (e.hom.obj x) (e.hom.obj y)
    have ht := functorHom_source_congr e.hom (strictIso_hom_inv_obj e x) (strictIso_hom_inv_obj e y)
    change (e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
      e.hom.map (e.inv.obj (e.hom.obj x)) (e.inv.obj (e.hom.obj y))) ≫
      eqToHom (congrArg₂ (fun a b : D => a ⟶[SSet.{u}] b)
        (congrArg e.hom.obj (strictIso_hom_inv_obj e x))
        (congrArg e.hom.obj (strictIso_hom_inv_obj e y))) = 𝟙 _ at h
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => e.inv.map (e.hom.obj x) (e.hom.obj y) ≫ f) ht).trans
        ((Category.assoc _ _ _).symm.trans h))

/-- For an isomorphism `e : C ≅ D` and objects `x,y`, the abbreviation for `isoHomIso e x y`, the
induced simplicial-set Hom isomorphism. -/
abbrev strictIsoHom {C D : Carrier.{u}} (e : C ≅ D) (x y : C) :
    (x ⟶[SSet.{u}] y) ≅ (e.hom.obj x ⟶[SSet.{u}] e.hom.obj y) :=
  isoHomIso e x y

end CategoryTheory.SimplicialEnrichment
