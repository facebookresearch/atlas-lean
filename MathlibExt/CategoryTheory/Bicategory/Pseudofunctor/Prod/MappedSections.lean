/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.StrongTrans
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEndpointNaturality
import
 MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks.Naturality
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.WhiskeringTransportEqualities
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransTransportComposition
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Coherence

/-!
# Whole mapped product-section actions with the original mapId comparisons

The arbitrary fixed action retains its entire source and target sections.
The given pseudofunctor on the variable factor contributes its actual mapId
Iso; right-whiskering identity naturality supplies the whole modification.
Both triple-action comparisons also retain the canonical right/mixed
composition Isos and complete endpoint equalities. These general weak
bicategory sources promote the existing source-private receiver proofs.
No tricategory, output-law or point-family naturality premise is used.
-/

section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CategoryTheory.Pseudofunctor.MappedSections

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/--
The section with its first component fixed commutes with the whole map of the variable factor
and its original
mapId modification.
-/
def sectRMapIso (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
        ((Pseudofunctor.id A).prodMap K) ≅
      StrongTrans.transportEndpoints (Pseudofunctor.sectR_comp_prodMap p K)
        (Pseudofunctor.sectR_comp_prodMap q K)
        (pfWhiskerLeft K (Bicategory.Prod.sectRStrongTrans (C := C) m)) := by
  let τ := pfWhiskerLeft K (Bicategory.Prod.sectRStrongTrans (C := C) m)
  let hP := Pseudofunctor.sectR_comp_prodMap p K
  let hQ := Pseudofunctor.sectR_comp_prodMap q K
  let W := StrongTrans.transportEndpoints hP hQ τ
  let c := fun b : B => (m, 𝟙 (K.obj b))
  have hApp (b : B) : W.app b = c b :=
    (eq_of_heq (StrongTrans.transportEndpoints_app_heq hP hQ τ b)).symm
  let L := StrongTrans.equalityComponent W c hApp
  have hNat {b b' : B} (f : b ⟶ b') : L.naturality f = τ.naturality f := by
    exact eq_of_heq ((StrongTrans.equalityComponent_naturality_heq W c hApp f).symm.trans
      (StrongTrans.transportEndpoints_naturality_heq hP hQ τ f))
  let N : pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
      ((Pseudofunctor.id A).prodMap K) ≅ L :=
    StrongTrans.isoMk (fun b => (Iso.refl m).prod (K.mapId b)) (by
      intro b b' f
      rw [hNat]
      apply Prod.ext
      · change (𝟙 p ◁ 𝟙 m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) =
          (𝟙 (𝟙 p ≫ m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) ≫ 𝟙 (m ≫ 𝟙 q)) ≫ (𝟙 m ▷ 𝟙 q)
        simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      · change K.map f ◁ (K.mapId b').hom ≫
          ((ρ_ (K.map f)).hom ≫ (λ_ (K.map f)).inv) =
            ((K.mapComp f (𝟙 b')).inv ≫
              K.map₂ ((ρ_ f).hom ≫ (λ_ f).inv) ≫ (K.mapComp (𝟙 b) f).hom) ≫
              (K.mapId b).hom ▷ K.map f
        exact pfWhiskerRight_one_nat (Pseudofunctor.id B) K f)
  exact N ≪≫ StrongTrans.equalityComponentIso W c hApp

/--
The section with its last component fixed retains the mapped variable factor and its original
whole mapId
comparison.
-/
def sectLMapIso (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
        (K.prodMap (Pseudofunctor.id A)) ≅
      StrongTrans.transportEndpoints (Pseudofunctor.sectL_comp_prodMap K p)
        (Pseudofunctor.sectL_comp_prodMap K q)
        (pfWhiskerLeft K (Bicategory.Prod.sectLStrongTrans (B := C) m)) := by
  let τ := pfWhiskerLeft K (Bicategory.Prod.sectLStrongTrans (B := C) m)
  let hP := Pseudofunctor.sectL_comp_prodMap K p
  let hQ := Pseudofunctor.sectL_comp_prodMap K q
  let W := StrongTrans.transportEndpoints hP hQ τ
  let c := fun b : B => (𝟙 (K.obj b), m)
  have hApp (b : B) : W.app b = c b :=
    (eq_of_heq (StrongTrans.transportEndpoints_app_heq hP hQ τ b)).symm
  let L := StrongTrans.equalityComponent W c hApp
  have hNat {b b' : B} (f : b ⟶ b') : L.naturality f = τ.naturality f := by
    exact eq_of_heq ((StrongTrans.equalityComponent_naturality_heq W c hApp f).symm.trans
      (StrongTrans.transportEndpoints_naturality_heq hP hQ τ f))
  let N : pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
      (K.prodMap (Pseudofunctor.id A)) ≅ L :=
    StrongTrans.isoMk (fun b => (K.mapId b).prod (Iso.refl m)) (by
      intro b b' f
      rw [hNat]
      apply Prod.ext
      · change K.map f ◁ (K.mapId b').hom ≫
          ((ρ_ (K.map f)).hom ≫ (λ_ (K.map f)).inv) =
            ((K.mapComp f (𝟙 b')).inv ≫
              K.map₂ ((ρ_ f).hom ≫ (λ_ f).inv) ≫ (K.mapComp (𝟙 b) f).hom) ≫
              (K.mapId b).hom ▷ K.map f
        exact pfWhiskerRight_one_nat (Pseudofunctor.id B) K f
      · change (𝟙 p ◁ 𝟙 m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) =
          (𝟙 (𝟙 p ≫ m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) ≫ 𝟙 (m ≫ 𝟙 q)) ≫ (𝟙 m ▷ 𝟙 q)
        simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id])
  exact N ≪≫ StrongTrans.equalityComponentIso W c hApp

/--
The complete first section endpoints retain both original composition orders and the mapped
product record.
-/
theorem sectRTripleBoundary (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) (p : A) :
    K.comp ((Bicategory.Prod.sectR p C).toPseudofunctor.comp J) =
      (Bicategory.Prod.sectR p B).toPseudofunctor.comp
        (((Pseudofunctor.id A).prodMap K).comp J) :=
  (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectR p C).toPseudofunctor J).symm.trans
    ((congrArg (fun P => P.comp J) (Pseudofunctor.sectR_comp_prodMap p K).symm).trans
      (Pseudofunctor.comp_assoc (Bicategory.Prod.sectR p B).toPseudofunctor
        ((Pseudofunctor.id A).prodMap K) J))

/--
The whole first section action passes through both supplied maps, retaining all original right
and mixed
composition Isos.
-/
def sectRTripleIso (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    StrongTrans.transportEndpoints (sectRTripleBoundary K J p)
        (sectRTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
          (((Pseudofunctor.id A).prodMap K).comp J)) ≅
      pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := C) m) J) := by
  let V := (Pseudofunctor.id A).prodMap K
  let η := Bicategory.Prod.sectRStrongTrans (C := B) m
  let τ := pfWhiskerLeft K (Bicategory.Prod.sectRStrongTrans (C := C) m)
  let hp := Pseudofunctor.sectR_comp_prodMap p K
  let hq := Pseudofunctor.sectR_comp_prodMap q K
  let hP := sectRTripleBoundary K J p
  let hQ := sectRTripleBoundary K J q
  let hA := Pseudofunctor.comp_assoc (Bicategory.Prod.sectR p B).toPseudofunctor V J
  let hB := Pseudofunctor.comp_assoc (Bicategory.Prod.sectR q B).toPseudofunctor V J
  let hU := hP.trans hA.symm
  let hW := hQ.trans hB.symm
  let U := pfWhiskerRight (pfWhiskerRight η V) J
  let U' := pfWhiskerRight (StrongTrans.transportEndpoints hp hq τ) J
  let T := pfWhiskerRight η (V.comp J)
  let U₀ := StrongTrans.transportEndpoints hU hW U
  let U₁ := StrongTrans.transportEndpoints hU hW U'
  let T₀ := StrongTrans.transportEndpoints hP hQ T
  let A₀ := pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := C) m) J)
  let e₀ : T₀ ≅ U₀ := StrongTrans.transportIsoEndpoints hU hW
    ((StrongTrans.transportEndpoints_heq hP hQ T).symm.trans
      (StrongTrans.transportEndpoints_heq hA hB T))
    (StrongTrans.transportEndpoints_heq hU hW U).symm
    (StrongTrans.rightComposite η V J).symm
  let e₁ : U₀ ≅ U₁ := StrongTrans.transportIsoEndpoints hU hW
    (StrongTrans.transportEndpoints_heq hU hW U).symm
    (StrongTrans.transportEndpoints_heq hU hW U').symm
    ((pfWhiskerRightFunctor _ _ J).mapIso (sectRMapIso K m))
  let hC := (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectR p C).toPseudofunctor J).symm
  let hD := (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectR q C).toPseudofunctor J).symm
  let e₂ : U₁ ≅ A₀ := StrongTrans.transportIsoEndpoints hC hD
    ((StrongTrans.transportEndpoints_heq hU hW U').symm.trans
      (StrongTrans.transportRight_heq hp hq τ J))
    (StrongTrans.transportEndpoints_heq hC.symm hD.symm A₀)
    (StrongTrans.mixed (Bicategory.Prod.sectRStrongTrans (C := C) m) K J)
  exact e₀ ≪≫ e₁ ≪≫ e₂

/--
The complete last section endpoints retain both original composition orders and the opposite
mapped product
record.
-/
theorem sectLTripleBoundary (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) (p : A) :
    K.comp ((Bicategory.Prod.sectL C p).toPseudofunctor.comp J) =
      (Bicategory.Prod.sectL B p).toPseudofunctor.comp
        ((K.prodMap (Pseudofunctor.id A)).comp J) :=
  (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectL C p).toPseudofunctor J).symm.trans
    ((congrArg (fun P => P.comp J) (Pseudofunctor.sectL_comp_prodMap K p).symm).trans
      (Pseudofunctor.comp_assoc (Bicategory.Prod.sectL B p).toPseudofunctor
        (K.prodMap (Pseudofunctor.id A)) J))

/--
The whole last section action passes through both supplied maps, retaining all original mapId
and mixed
composition Isos.
-/
def sectLTripleIso (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    StrongTrans.transportEndpoints (sectLTripleBoundary K J p)
        (sectLTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
          ((K.prodMap (Pseudofunctor.id A)).comp J)) ≅
      pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := C) m) J) := by
  let V := K.prodMap (Pseudofunctor.id A)
  let η := Bicategory.Prod.sectLStrongTrans (B := B) m
  let τ := pfWhiskerLeft K (Bicategory.Prod.sectLStrongTrans (B := C) m)
  let hp := Pseudofunctor.sectL_comp_prodMap K p
  let hq := Pseudofunctor.sectL_comp_prodMap K q
  let hP := sectLTripleBoundary K J p
  let hQ := sectLTripleBoundary K J q
  let hA := Pseudofunctor.comp_assoc (Bicategory.Prod.sectL B p).toPseudofunctor V J
  let hB := Pseudofunctor.comp_assoc (Bicategory.Prod.sectL B q).toPseudofunctor V J
  let hU := hP.trans hA.symm
  let hW := hQ.trans hB.symm
  let U := pfWhiskerRight (pfWhiskerRight η V) J
  let U' := pfWhiskerRight (StrongTrans.transportEndpoints hp hq τ) J
  let T := pfWhiskerRight η (V.comp J)
  let U₀ := StrongTrans.transportEndpoints hU hW U
  let U₁ := StrongTrans.transportEndpoints hU hW U'
  let T₀ := StrongTrans.transportEndpoints hP hQ T
  let A₀ := pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := C) m) J)
  let e₀ : T₀ ≅ U₀ := StrongTrans.transportIsoEndpoints hU hW
    ((StrongTrans.transportEndpoints_heq hP hQ T).symm.trans
      (StrongTrans.transportEndpoints_heq hA hB T))
    (StrongTrans.transportEndpoints_heq hU hW U).symm
    (StrongTrans.rightComposite η V J).symm
  let e₁ : U₀ ≅ U₁ := StrongTrans.transportIsoEndpoints hU hW
    (StrongTrans.transportEndpoints_heq hU hW U).symm
    (StrongTrans.transportEndpoints_heq hU hW U').symm
    ((pfWhiskerRightFunctor _ _ J).mapIso (sectLMapIso K m))
  let hC := (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectL C p).toPseudofunctor J).symm
  let hD := (Pseudofunctor.comp_assoc K (Bicategory.Prod.sectL C q).toPseudofunctor J).symm
  let e₂ : U₁ ≅ A₀ := StrongTrans.transportIsoEndpoints hC hD
    ((StrongTrans.transportEndpoints_heq hU hW U').symm.trans
      (StrongTrans.transportRight_heq hp hq τ J))
    (StrongTrans.transportEndpoints_heq hC.symm hD.symm A₀)
    (StrongTrans.mixed (Bicategory.Prod.sectLStrongTrans (B := C) m) K J)
  exact e₀ ≪≫ e₁ ≪≫ e₂

end CategoryTheory.Pseudofunctor.MappedSections
