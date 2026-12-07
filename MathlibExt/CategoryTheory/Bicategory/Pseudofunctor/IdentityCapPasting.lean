/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import MathlibExt.CategoryTheory.Bicategory.Coherence.IdentityCaps

/-!
# Actual weak pseudofunctor images of capped identity words

Mapping a cap retains both the map of its original two-cell and the actual
identity comparison of the weak pseudofunctor. Its binary compositor and
the strong naturality square of a capped loop have the resulting cap
formulas. No identity image is replaced by an equality of one-cells.
-/

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

noncomputable section

/-- Map the given complete identity cap through the actual weak identity comparison. -/
def mapIdentityCap (F : A ⥤ᵖ B) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    F.map p ≅ 𝟙 (F.obj x) := F.map₂Iso c ≪≫ F.mapId x

/-- Both the mapped original cap and the weak mapId remain in its forward component. -/
theorem mapIdentityCap_hom (F : A ⥤ᵖ B) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    (mapIdentityCap F c).hom = F.map₂ c.hom ≫ (F.mapId x).hom := rfl

/-- The inverse cap retains the inverse weak mapId before the mapped inverse input. -/
theorem mapIdentityCap_inv (F : A ⥤ᵖ B) {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    (mapIdentityCap F c).inv = (F.mapId x).inv ≫ F.map₂ c.inv := rfl

/-- Mapping retains the whole given cap across its original component equality. -/
theorem mapIdentityCap_heq (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (h : p = q) (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (hCap : HEq c d) :
    HEq (mapIdentityCap F c) (mapIdentityCap F d) := by
  cases h
  cases eq_of_heq hCap
  rfl

/-- Mapping the identity cap gives the actual weak pseudofunctor identity comparison. -/
theorem mapIdentityCap_refl (F : A ⥤ᵖ B) (x : A) :
    mapIdentityCap F (Iso.refl (𝟙 x)) = F.mapId x := by
  apply Iso.ext
  change F.map₂ (𝟙 (𝟙 x)) ≫ (F.mapId x).hom = (F.mapId x).hom
  rw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The identity pseudofunctor maps the given complete cap to that same cap. -/
theorem id_mapIdentityCap {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    mapIdentityCap (Pseudofunctor.id A) c = c := by
  apply Iso.ext
  change c.hom ≫ 𝟙 (𝟙 x) = c.hom
  exact Category.comp_id _

/-- Composition keeps the first weak cap map and the second weak cap map in their native order. -/
theorem comp_mapIdentityCap (F : A ⥤ᵖ B) (G : B ⥤ᵖ C)
    {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    mapIdentityCap (F.comp G) c = mapIdentityCap G (mapIdentityCap F c) := by
  apply Iso.ext
  change G.map₂ (F.map₂ c.hom) ≫
      (G.map₂ (F.mapId x).hom ≫ (G.mapId (F.obj x)).hom) =
    G.map₂ (F.map₂ c.hom ≫ (F.mapId x).hom) ≫ (G.mapId (F.obj x)).hom
  rw [PrelaxFunctor.map₂_comp, Category.assoc]

/-- The full two-cell image preserves the comparison of independently selected input caps. -/
theorem map₂Iso_identityCap_comparison (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    F.map₂Iso (NormalizedIdentityTriangles.comparison c d) =
      NormalizedIdentityTriangles.comparison (mapIdentityCap F c) (mapIdentityCap F d) := by
  apply Iso.ext
  change F.map₂ (c.hom ≫ d.inv) =
    (F.map₂ c.hom ≫ (F.mapId x).hom) ≫ ((F.mapId x).inv ≫ F.map₂ d.inv)
  simp only [PrelaxFunctor.map₂_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- A separately computed actual Iso may be mapped without losing either weak identity cap. -/
theorem map₂Iso_eq_identityCap_comparison (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) (X : p ≅ q)
    (hX : X = NormalizedIdentityTriangles.comparison c d) :
    F.map₂Iso X = NormalizedIdentityTriangles.comparison (mapIdentityCap F c) (mapIdentityCap F d) := by
  rw [hX]
  exact map₂Iso_identityCap_comparison F c d

/-- The entire binary compositor preserves the full cap on its original composite input. -/
theorem mapComp_identityCap_comparison (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    F.mapComp p q = NormalizedIdentityTriangles.comparison
      (mapIdentityCap F (compIdentityCap c d))
      (compIdentityCap (mapIdentityCap F c) (mapIdentityCap F d)) := by
  apply IdentityCaps.eq_comparison_of_trans_cap
  apply Iso.ext
  change (F.mapComp p q).hom ≫
      (F.map₂ c.hom ≫ (F.mapId x).hom) ▷ F.map q ≫ (λ_ (F.map q)).hom ≫
      F.map₂ d.hom ≫ (F.mapId x).hom =
    F.map₂ (c.hom ▷ q ≫ (λ_ q).hom ≫ d.hom) ≫ (F.mapId x).hom
  simp only [PrelaxFunctor.map₂_comp, comp_whiskerRight, Category.assoc]
  rw [F.map₂_whisker_right c.hom q, F.map₂_left_unitor q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Its inverse has the independently computed composite cap and original mapped input cap. -/
theorem mapComp_symm_identityCap_comparison (F : A ⥤ᵖ B) {x : A} {p q : x ⟶ x}
    (c : p ≅ 𝟙 x) (d : q ≅ 𝟙 x) :
    (F.mapComp p q).symm = NormalizedIdentityTriangles.comparison
      (compIdentityCap (mapIdentityCap F c) (mapIdentityCap F d))
      (mapIdentityCap F (compIdentityCap c d)) := by
  rw [mapComp_identityCap_comparison F c d]
  exact IdentityCaps.comparison_symm _ _

/-- The original weak identity comparison is itself the comparison to the identity cap. -/
theorem mapId_identityCap_comparison (F : A ⥤ᵖ B) (x : A) :
    F.mapId x = NormalizedIdentityTriangles.comparison (mapIdentityCap F (Iso.refl (𝟙 x)))
      (Iso.refl (𝟙 (F.obj x))) := by
  rw [mapIdentityCap_refl]
  apply Iso.ext
  exact (Category.comp_id _).symm

/-- Strong naturality on a capped loop follows from its actual identity and two-cell laws. -/
theorem StrongTrans.naturality_identityCap {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    eta.naturality p =
      whiskerRightIso (mapIdentityCap F c) (eta.app x) ≪≫ λ_ (eta.app x) ≪≫
        (ρ_ (eta.app x)).symm ≪≫
          (whiskerLeftIso (eta.app x) (mapIdentityCap G c)).symm := by
  apply Iso.ext
  rw [StrongTrans.naturality_naturality_hom eta c.symm,
    StrongTrans.naturality_id_hom eta x]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_inv, mapIdentityCap_hom,
    mapIdentityCap_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The reverse naturality corridor is the reverse of the same complete original cap corridor. -/
theorem StrongTrans.naturality_identityCap_symm {F G : A ⥤ᵖ B} (eta : F ⟶ G)
    {x : A} {p : x ⟶ x} (c : p ≅ 𝟙 x) :
    (eta.naturality p).symm =
      whiskerLeftIso (eta.app x) (mapIdentityCap G c) ≪≫ ρ_ (eta.app x) ≪≫
        (λ_ (eta.app x)).symm ≪≫
          (whiskerRightIso (mapIdentityCap F c) (eta.app x)).symm := by
  rw [StrongTrans.naturality_identityCap eta c]
  apply Iso.ext
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    Category.assoc]

end
end CategoryTheory.Pseudofunctor
