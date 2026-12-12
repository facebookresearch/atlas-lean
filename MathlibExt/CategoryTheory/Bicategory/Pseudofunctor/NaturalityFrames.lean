/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.NaturalityInputFrames
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ComponentTransportPasting

/-!
# Naturality through component and map isomorphisms

The native strong transformation and its given pseudofunctors retain their
actual components, map comparisons, selected isomorphisms and full naturality
equations. These operations are defined over arbitrary bicategories, with
independent source and target universes.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wC vC uC wD vD uD

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {P Q : C ⥤ᵖ D}

/-- Both actual source map frames and component comparisons retain the given native naturality Iso. -/
def sourceSquareIso (τ : P ⟶ Q) {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u) : p ≫ cY ≅ cX ≫ q :=
  whiskerRightIso S cY ≪≫ whiskerLeftIso (P.map u) L ≪≫
    τ.naturality u ≪≫ whiskerRightIso K.symm (Q.map u) ≪≫ whiskerLeftIso cX T.symm

/-- Reflexive source map comparisons leave precisely the two genuine component frames. -/
theorem sourceSquareIso_reflMaps (τ : P ⟶ Q) {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y) :
    sourceSquareIso τ u K L (Iso.refl (P.map u)) (Iso.refl (Q.map u)) =
      whiskerLeftIso (P.map u) L ≪≫ τ.naturality u ≪≫
        whiskerRightIso K.symm (Q.map u) := by
  apply Iso.ext
  simp only [sourceSquareIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The same source square is the native naturality between its two full endpoint normalizers. -/
theorem sourceSquareIso_endpointPasting (τ : P ⟶ Q) {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u) :
    sourceSquareIso τ u K L S T =
      (whiskerRightIso S cY ≪≫ whiskerLeftIso (P.map u) L) ≪≫ τ.naturality u ≪≫
        (whiskerRightIso K q ≪≫ whiskerLeftIso (τ.app X) T).symm := by
  apply Iso.ext
  simp only [sourceSquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  rw [Bicategory.whisker_exchange K.inv T.inv]

/-- Native source identity naturality survives the same actual component comparison at both ends. -/
theorem sourceSquareIso_componentIdentity (τ : P ⟶ Q) (X : C)
    {c : P.obj X ⟶ Q.obj X} (K : c ≅ τ.app X) :
    (sourceSquareIso τ (𝟙 X) K K (Iso.refl (P.map (𝟙 X)))
      (Iso.refl (Q.map (𝟙 X)))).hom ≫ c ◁ (Q.mapId X).hom =
      (P.mapId X).hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv := by
  simp only [sourceSquareIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Bicategory.whisker_exchange, τ.naturality_id_assoc]
  rw [Bicategory.whisker_exchange_assoc, Bicategory.leftUnitor_naturality_assoc,
    Bicategory.rightUnitor_inv_naturality_assoc]
  rw [← Bicategory.comp_whiskerRight, K.hom_inv_id,
    Bicategory.id_whiskerRight, Category.comp_id]

/-- Native source composition naturality retains the three actual component comparisons. -/
theorem sourceSquareIso_componentComposition (τ : P ⟶ Q) {X Y Z : C}
    (u : X ⟶ Y) (v : Y ⟶ Z)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y} {cZ : P.obj Z ⟶ Q.obj Z}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y) (M : cZ ≅ τ.app Z) :
    (sourceSquareIso τ (u ≫ v) K M (Iso.refl (P.map (u ≫ v)))
      (Iso.refl (Q.map (u ≫ v)))).hom ≫ cX ◁ (Q.mapComp u v).hom =
      (P.mapComp u v).hom ▷ cZ ≫ (α_ (P.map u) (P.map v) cZ).hom ≫
        P.map u ◁ (sourceSquareIso τ v L M (Iso.refl (P.map v))
          (Iso.refl (Q.map v))).hom ≫ (α_ (P.map u) cY (Q.map v)).inv ≫
        (sourceSquareIso τ u K L (Iso.refl (P.map u))
          (Iso.refl (Q.map u))).hom ▷ Q.map v ≫ (α_ cX (Q.map u) (Q.map v)).hom := by
  have hp := congrArg Iso.hom (Bicategory.horizontalNaturalityPaste_componentTransport
    (P.map u) (P.map v) (Q.map u) (Q.map v) K L M (τ.naturality u) (τ.naturality v))
  simp only [sourceSquareIso, Bicategory.horizontalNaturalityPaste,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.id_comp, Category.comp_id, Category.assoc] at hp ⊢
  rw [← Bicategory.whisker_exchange, τ.naturality_comp_assoc,
    Bicategory.whisker_exchange_assoc]
  exact congrArg (fun γ => (P.mapComp u v).hom ▷ cZ ≫ γ) hp.symm

/-- Naturality on arbitrary source three-cells survives all four map frames and both components. -/
theorem sourceSquareIso_naturality (τ : P ⟶ Q) {X Y : C} {u v : X ⟶ Y} (Γ : u ⟶ v)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p p' : P.obj X ⟶ P.obj Y} {q q' : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (S' : p' ≅ P.map v)
    (T : q ≅ Q.map u) (T' : q' ≅ Q.map v) :
    (S.hom ≫ P.map₂ Γ ≫ S'.inv) ▷ cY ≫ (sourceSquareIso τ v K L S' T').hom =
      (sourceSquareIso τ u K L S T).hom ≫ cX ◁ (T.hom ≫ Q.map₂ Γ ≫ T'.inv) := by
  simp only [sourceSquareIso, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    Bicategory.inv_hom_whiskerRight_assoc, Bicategory.whiskerLeft_inv_hom_assoc]
  rw [← Bicategory.whisker_exchange_assoc (P.map₂ Γ) L.hom,
    τ.naturality_naturality_assoc Γ, Bicategory.whisker_exchange_assoc K.inv (Q.map₂ Γ)]

/-- The two actual outer composition frames retain the same complete source naturality equation. -/
theorem sourceSquareIso_outerFrames (τ : P ⟶ Q) {X Y : C} {u v : X ⟶ Y} (Γ : u ⟶ v)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p p' : P.obj X ⟶ P.obj Y} {q q' : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (S' : p' ≅ P.map v)
    (T : q ≅ Q.map u) (T' : q' ≅ Q.map v)
    {s s' t t' : P.obj X ⟶ Q.obj Y}
    (N : s ≅ p ≫ cY) (N' : s' ≅ p' ≫ cY)
    (M : t ≅ cX ≫ q) (M' : t' ≅ cX ≫ q') :
    (N.hom ≫ (S.hom ≫ P.map₂ Γ ≫ S'.inv) ▷ cY ≫ N'.inv) ≫
        (N'.hom ≫ (sourceSquareIso τ v K L S' T').hom ≫ M'.inv) =
      (N.hom ≫ (sourceSquareIso τ u K L S T).hom ≫ M.inv) ≫
        (M.hom ≫ cX ◁ (T.hom ≫ Q.map₂ Γ ≫ T'.inv) ≫ M'.inv) := by
  have h := congrArg (fun γ => N.hom ≫ γ ≫ M'.inv)
    (sourceSquareIso_naturality τ Γ K L S S' T T')
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- A native source modification retains its same arbitrary component cell through the actual map frames. -/
theorem sourceSquareIso_modification {τ σ : P ⟶ Q} (Γ : τ ⟶ σ)
    {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    {dX : P.obj X ⟶ Q.obj X} {dY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    (K' : dX ≅ σ.app X) (L' : dY ≅ σ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u) :
    p ◁ (L.hom ≫ Γ.as.app Y ≫ L'.inv) ≫ (sourceSquareIso σ u K' L' S T).hom =
      (sourceSquareIso τ u K L S T).hom ≫ (K.hom ≫ Γ.as.app X ≫ K'.inv) ▷ q := by
  simp only [sourceSquareIso, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [Bicategory.whisker_exchange_assoc S.hom (L.hom ≫ Γ.as.app Y ≫ L'.inv)]
  rw [Bicategory.whisker_exchange (K.hom ≫ Γ.as.app X ≫ K'.inv) T.inv]
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_inv_hom_assoc, Bicategory.inv_hom_whiskerRight_assoc]
  rw [Γ.as.naturality_assoc u]

/-- Both actual outer composition frames retain the same native source modification equation. -/
theorem sourceSquareIso_modification_outerFrames {τ σ : P ⟶ Q} (Γ : τ ⟶ σ)
    {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    {dX : P.obj X ⟶ Q.obj X} {dY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    (K' : dX ≅ σ.app X) (L' : dY ≅ σ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u)
    {s s' t t' : P.obj X ⟶ Q.obj Y}
    (N : s ≅ p ≫ cY) (N' : s' ≅ p ≫ dY)
    (M : t ≅ cX ≫ q) (M' : t' ≅ dX ≫ q) :
    (N.hom ≫ p ◁ (L.hom ≫ Γ.as.app Y ≫ L'.inv) ≫ N'.inv) ≫
        (N'.hom ≫ (sourceSquareIso σ u K' L' S T).hom ≫ M'.inv) =
      (N.hom ≫ (sourceSquareIso τ u K L S T).hom ≫ M.inv) ≫
        (M.hom ≫ (K.hom ≫ Γ.as.app X ≫ K'.inv) ▷ q ≫ M'.inv) := by
  have h := congrArg (fun γ => N.hom ≫ γ ≫ M'.inv)
    (sourceSquareIso_modification Γ u K L K' L' S T)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Equal source one-cell values retype the same full naturality Iso and both actual component frames. -/
theorem framedNaturality_of_heq {a b c d : D}
    {p p' : a ⟶ b} {q q' : c ⟶ d} {cX cX' : a ⟶ c} {cY cY' : b ⟶ d}
    (ep : p = p') (eq : q = q') (ecX : cX = cX') (ecY : cY = cY')
    (N : p ≫ cY ≅ cX ≫ q) (N' : p' ≫ cY' ≅ cX' ≫ q')
    (hN : HEq N N') {x : a ⟶ c} {y : b ⟶ d} (K : x ≅ cX) (L : y ≅ cY) :
    whiskerLeftIso p L ≪≫ N ≪≫ whiskerRightIso K.symm q =
      whiskerRightIso (eqToIso ep) y ≪≫
        whiskerLeftIso p' (L ≪≫ eqToIso ecY) ≪≫ N' ≪≫
        whiskerRightIso (K ≪≫ eqToIso ecX).symm q' ≪≫
        whiskerLeftIso x (eqToIso eq).symm := by
  cases ep
  cases eq
  cases ecX
  cases ecY
  cases eq_of_heq hN
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- A source cell retains its actual value after exact one-cell endpoint equality retyping. -/
theorem sourceCell_of_heq {a b : D} {p p' q q' : a ⟶ b}
    (ep : p = p') (eq : q = q') (Γ : p ⟶ q) (Γ' : p' ⟶ q') (hΓ : HEq Γ Γ') :
    Γ = eqToHom ep ≫ Γ' ≫ eqToHom eq.symm := by
  cases ep
  cases eq
  cases eq_of_heq hΓ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

#print axioms sourceSquareIso_naturality
#print axioms sourceSquareIso_outerFrames
#print axioms sourceSquareIso_modification
#print axioms sourceSquareIso_endpointPasting
#print axioms sourceSquareIso_componentIdentity
#print axioms sourceSquareIso_componentComposition
#print axioms sourceSquareIso_modification_outerFrames

end CategoryTheory.Pseudofunctor.StrongTrans
