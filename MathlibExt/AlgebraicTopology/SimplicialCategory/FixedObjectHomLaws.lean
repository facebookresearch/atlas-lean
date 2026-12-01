/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabels
import MathlibExt.CategoryTheory.Enriched.HomEqualityTransport

/-!
# Identities and composition under Hom transport

In a simplicial category labelled by `O`, evaluate identities and composition at labelled vertices.
Transport along equalities of objects preserves these operations, and a fixed-label enriched functor
preserves them under its Hom maps. These identities express the enriched functor laws at each label
and label triple.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory

namespace CategoryTheory.SimplicialEnrichment.FixedObjects

variable {O : Type u}

/--
For a labelled simplicial category `C` and label `x : O`, its enriched identity map at `vertex C x`.
-/
abbrev identityMap (C : FixedObjects O) (x : O) : 𝟙_ SSet.{u} ⟶ hom C x x :=
  eId SSet.{u} (vertex C x)

/--
For a labelled simplicial category `C` and labels `x y z : O`, its enriched composition map at those
vertices.
-/
abbrev compositionMap (C : FixedObjects O) (x y z : O) :
    hom C x y ⊗ hom C y z ⟶ hom C x z :=
  eComp SSet.{u} (vertex C x) (vertex C y) (vertex C z)

/--
Given an equality `a = b` of objects of a simplicial category, transporting its enriched identity
along the induced Hom-object equality gives the identity at `b`.
-/
theorem identity_eqToHom (C : Carrier.{u}) {a b : C} (h : a = b) :
    eId SSet.{u} a ≫ eqToHom (by rw [h] : (a ⟶[SSet.{u}] a) = (b ⟶[SSet.{u}] b)) =
      eId SSet.{u} b :=
  EnrichedHomEqualityTransport.identity h

/--
Given equalities `a = a′`, `b = b′`, and `c = c′`, transporting enriched composition on its target
Hom object equals transporting both input Hom objects and then composing at the new objects.
-/
theorem composition_eqToHom (C : Carrier.{u}) {a b c a' b' c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp SSet.{u} a b c ≫ eqToHom (by rw [ha, hc] :
      (a ⟶[SSet.{u}] c) = (a' ⟶[SSet.{u}] c')) =
        (eqToHom (by rw [ha, hb] : (a ⟶[SSet.{u}] b) = (a' ⟶[SSet.{u}] b')) ⊗ₘ
          eqToHom (by rw [hb, hc] : (b ⟶[SSet.{u}] c) = (b' ⟶[SSet.{u}] c'))) ≫
            eComp SSet.{u} a' b' c' :=
  EnrichedHomEqualityTransport.composition ha hb hc

/--
For a fixed-label enriched functor `F : C ⟶ D` and label `x : O`, the Hom map of `F` preserves the
enriched identity at `x`.
-/
theorem identityMap_homMap {C D : FixedObjects O} (F : C ⟶ D) (x : O) :
    identityMap C x ≫ homMap F x x = identityMap D x := by
  change eId SSet.{u} (vertex C x) ≫
      (F.val.map (vertex C x) (vertex C x) ≫ eqToHom _) = eId SSet.{u} (vertex D x)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ eqToHom _) (F.val.map_id (vertex C x))).trans
      (identity_eqToHom D.val (map_vertex F x)))

/--
For a fixed-label enriched functor `F : C ⟶ D` and labels `x y z : O`, the Hom maps of `F` preserve
enriched composition.
-/
theorem compositionMap_homMap {C D : FixedObjects O} (F : C ⟶ D) (x y z : O) :
    compositionMap C x y z ≫ homMap F x z =
      (homMap F x y ⊗ₘ homMap F y z) ≫ compositionMap D x y z := by
  have hF := congrArg (fun k => k ≫ eqToHom
      (by rw [map_vertex F x, map_vertex F z]))
    (F.val.map_comp (vertex C x) (vertex C y) (vertex C z))
  have ht := composition_eqToHom D.val (map_vertex F x) (map_vertex F y) (map_vertex F z)
  have hT := congrArg (fun k =>
    (F.val.map (vertex C x) (vertex C y) ⊗ₘ F.val.map (vertex C y) (vertex C z)) ≫ k) ht
  change eComp SSet.{u} (vertex C x) (vertex C y) (vertex C z) ≫
      (F.val.map (vertex C x) (vertex C z) ≫ eqToHom _) =
    ((F.val.map (vertex C x) (vertex C y) ≫ eqToHom _) ⊗ₘ
      (F.val.map (vertex C y) (vertex C z) ≫ eqToHom _)) ≫
        eComp SSet.{u} (vertex D x) (vertex D y) (vertex D z)
  simpa only [Category.assoc, ← tensorHom_comp_tensorHom] using
    (Category.assoc _ _ _).symm.trans (hF.trans
      ((Category.assoc _ _ _).trans hT))

end CategoryTheory.SimplicialEnrichment.FixedObjects
