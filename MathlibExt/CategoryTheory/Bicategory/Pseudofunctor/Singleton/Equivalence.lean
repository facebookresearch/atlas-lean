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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Singleton.Normalization
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Component transformations and equivalences over a singleton bicategory

An arbitrary chosen one-cell extends to a whole strong transformation over
the singleton source. A specified adjoint equivalence extends with all four
chosen fields unchanged. Source and target universes remain independent.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.SingletonSource

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wC vC uC

variable {T : Type uT} [Bicategory.{wT, vT} T] [Subsingleton T]
  [∀ a b : T, Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)]
  (t : T) {C : Type uC} [Bicategory.{wC, vC} C]

omit [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Reindex the supplied adjoint equivalence without changing its four fields. -/
def componentEquivalence (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) (a : T) :
    Bicategory.Equivalence (P.obj a) (Q.obj a) := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  exact e

omit [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Reindex the chosen one-cell over the singleton object type. -/
def componentApp (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) (a : T) : P.obj a ⟶ Q.obj a := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  exact h

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The component square transports the source arrow to its selected identity. -/
def componentNaturality (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t)
    {a b : T} (f : a ⟶ b) :
    P.map f ≫ componentApp t P Q h b ≅ componentApp t P Q h a ≫ Q.map f := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  have hb : b = t := Subsingleton.elim _ _
  subst b
  have hf : f = 𝟙 t := Subsingleton.elim _ _
  subst f
  exact whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
    whiskerLeftIso h (Q.mapId t).symm

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Both source transports occur in the full square at an endomorphism. -/
theorem componentNaturality_point (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) (f : t ⟶ t) :
    componentNaturality t P Q h f =
      whiskerRightIso (eqToIso (congrArg P.map (Subsingleton.elim f (𝟙 t)))) h ≪≫
        whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
          whiskerLeftIso h (Q.mapId t).symm ≪≫
            whiskerLeftIso h (eqToIso (congrArg Q.map (Subsingleton.elim f (𝟙 t)))).symm := by
  have hf : f = 𝟙 t := Subsingleton.elim _ _
  subst f
  apply Iso.ext
  simp only [componentNaturality, eqToIso_refl]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, Iso.refl_inv, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- Every chosen component gives a full strong transformation over the terminal source. -/
def componentTransformation (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) : P ⟶ Q where
  app a := componentApp t P Q h a
  naturality := componentNaturality t P Q h
  naturality_naturality {a b} {f g} eta := by
    have ha : a = t := Subsingleton.elim _ _
    subst a
    have hb : b = t := Subsingleton.elim _ _
    subst b
    have hf : f = 𝟙 t := Subsingleton.elim _ _
    have hg : g = 𝟙 t := Subsingleton.elim _ _
    subst f
    subst g
    have hEta : eta = 𝟙 (𝟙 t) := Subsingleton.elim _ _
    subst eta
    simp only [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  naturality_id a := by
    have ha : a = t := Subsingleton.elim _ _
    subst a
    simp only [componentNaturality, componentApp, Iso.trans_hom,
      Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    with_unfolding_all bicat_normalize
  naturality_comp {a b c} f g := by
    have ha : a = t := Subsingleton.elim _ _
    subst a
    have hb : b = t := Subsingleton.elim _ _
    subst b
    have hc : c = t := Subsingleton.elim _ _
    subst c
    have hf : f = 𝟙 t := Subsingleton.elim _ _
    have hg : g = 𝟙 t := Subsingleton.elim _ _
    subst f
    subst g
    with_unfolding_all change
      (componentNaturality t P Q h (𝟙 t ≫ 𝟙 t)).hom ≫
          (h ◁ (Q.mapComp (𝟙 t) (𝟙 t)).hom) =
        ((P.mapComp (𝟙 t) (𝟙 t)).hom ▷ h) ≫
          (α_ (P.map (𝟙 t)) (P.map (𝟙 t)) h).hom ≫
            (P.map (𝟙 t) ◁ (componentNaturality t P Q h (𝟙 t)).hom) ≫
              (α_ (P.map (𝟙 t)) h (Q.map (𝟙 t))).inv ≫
                ((componentNaturality t P Q h (𝟙 t)).hom ▷ Q.map (𝟙 t)) ≫
                  (α_ h (Q.map (𝟙 t)) (Q.map (𝟙 t))).hom
    rw [componentNaturality_point, unit_mapComp_hom t P, unit_mapComp_hom t Q]
    let J := P.map (𝟙 t)
    let K := Q.map (𝟙 t)
    let M := P.mapId t
    let L := Q.mapId t
    let EP := eqToIso (congrArg P.map (Subsingleton.elim (𝟙 t ≫ 𝟙 t) (𝟙 t)))
    let EQ := eqToIso (congrArg Q.map (Subsingleton.elim (𝟙 t ≫ 𝟙 t) (𝟙 t)))
    let N := whiskerRightIso M h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫ whiskerLeftIso h L.symm
    have hScalar :
        N.hom ≫ h ◁ ((ρ_ K).inv ≫ K ◁ L.inv) =
          ((ρ_ J).inv ≫ J ◁ M.inv) ▷ h ≫
            (α_ J J h).hom ≫ J ◁ N.hom ≫ (α_ J h K).inv ≫
              N.hom ▷ K ≫ (α_ h K K).hom := by
      simp only [N, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      bicat_normalize
    simp only [componentNaturality, componentApp, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, Category.assoc]
    with_unfolding_all change
      (EP.hom ▷ h) ≫ (M.hom ▷ h) ≫ (λ_ h).hom ≫ (ρ_ h).inv ≫
          (h ◁ L.inv) ≫ (h ◁ EQ.inv) ≫
            (h ◁ (EQ.hom ≫ (ρ_ K).inv ≫ K ◁ L.inv)) =
        ((EP.hom ≫ (ρ_ J).inv ≫ J ◁ M.inv) ▷ h) ≫
          (α_ J J h).hom ≫ (J ◁ N.hom) ≫ (α_ J h K).inv ≫
            (N.hom ▷ K) ≫ (α_ h K K).hom
    calc
      _ = (EP.hom ▷ h) ≫ (N.hom ≫ h ◁ ((ρ_ K).inv ≫ K ◁ L.inv)) := by
        simp only [N, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          Bicategory.whiskerLeft_comp, Category.assoc]
        rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp_assoc]
        simp only [Category.assoc, EQ.inv_hom_id, Category.comp_id, whiskerLeftIso_hom,
          Iso.symm_hom]
      _ = (EP.hom ▷ h) ≫
          (((ρ_ J).inv ≫ J ◁ M.inv) ▷ h ≫
            (α_ J J h).hom ≫ J ◁ N.hom ≫ (α_ J h K).inv ≫
              N.hom ▷ K ≫ (α_ h K K).hom) := congrArg (fun z => (EP.hom ▷ h) ≫ z) hScalar
      _ = _ := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc]

/-- The constructed transformation evaluates to exactly the supplied one-cell. -/
@[simp] theorem componentTransformation_app_point (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) :
    (componentTransformation t P Q h).app t = h := rfl

/-- Its identity square retains both original pseudofunctor identity comparisons. -/
theorem componentTransformation_naturality_point (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) :
    (componentTransformation t P Q h).naturality (𝟙 t) =
      whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
        whiskerLeftIso h (Q.mapId t).symm := rfl

/-- Retain the established specified-equivalence specialization. -/
def componentStrongTrans (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) : P ⟶ Q :=
  componentTransformation t P Q e.hom

/-- The forward component is literally the supplied one-cell. -/
@[simp]
theorem componentStrongTrans_app_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    (componentStrongTrans t P Q e).app t = e.hom := rfl

/-- Both independent weak-unit arrows occur in the specified naturality Iso. -/
@[simp]
theorem componentStrongTrans_naturality_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    (componentStrongTrans t P Q e).naturality (𝟙 t) =
      Bicategory.whiskerRightIso (P.mapId t) e.hom ≪≫
        λ_ e.hom ≪≫ (ρ_ e.hom).symm ≪≫
          Bicategory.whiskerLeftIso e.hom (Q.mapId t).symm := rfl

omit [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Reindexing at the selected object retains the full supplied equivalence. -/
@[simp]
theorem componentEquivalence_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    componentEquivalence t P Q e t = e := rfl

/-- The specified pointwise left adjoint is the actual strong-transformation component. -/
theorem componentEquivalence_hom (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) (a : T) :
    (componentEquivalence t P Q e a).hom = (componentStrongTrans t P Q e).app a := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  rfl

/-- The complete unit-pseudofunctor equivalence with the original specified
component adjunction. No desired compatibility law is an input. -/
def equivalenceOfComponent (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    Bicategory.Equivalence P Q :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence
    (componentStrongTrans t P Q e) (componentEquivalence t P Q e)
    (componentEquivalence_hom t P Q e)

/-- The entire assembled forward comparison is the actual specified strong transformation. -/
@[simp]
theorem equivalenceOfComponent_hom (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    (equivalenceOfComponent t P Q e).hom = componentStrongTrans t P Q e := rfl

/-- The assembled left adjoint evaluates to exactly the supplied component. -/
@[simp]
theorem equivalenceOfComponent_hom_app_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    (equivalenceOfComponent t P Q e).hom.app t = e.hom := rfl

/-- The assembled inverse evaluates to the supplied inverse one-cell. -/
@[simp]
theorem equivalenceOfComponent_inv_app_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    (equivalenceOfComponent t P Q e).inv.app t = e.inv := by
  change (Pseudofunctor.StrongTrans.pointwiseInverse
    (componentStrongTrans t P Q e) (componentEquivalence t P Q e)
    (componentEquivalence_hom t P Q e)).app t = e.inv
  rw [Pseudofunctor.StrongTrans.pointwiseInverse_app]
  rfl

/-- The whole unit modification evaluates to the supplied unit Iso. -/
theorem equivalenceOfComponent_unit_app_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    Pseudofunctor.modIsoApp (equivalenceOfComponent t P Q e).unit t = e.unit := by
  apply Iso.ext
  change (Pseudofunctor.StrongTrans.pointwiseInverseUnitModIso
    (componentStrongTrans t P Q e) (componentEquivalence t P Q e)
    (componentEquivalence_hom t P Q e)).hom.as.app t = e.unit.hom
  rw [Pseudofunctor.StrongTrans.pointwiseInverseUnitModIso_hom_app]
  change (e.unit ≪≫ Iso.refl (e.hom ≫ e.inv)).hom = e.unit.hom
  rw [Iso.trans_refl]

/-- The whole counit modification evaluates to the supplied counit Iso. -/
theorem equivalenceOfComponent_counit_app_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    Pseudofunctor.modIsoApp (equivalenceOfComponent t P Q e).counit t = e.counit := by
  apply Iso.ext
  change (Pseudofunctor.StrongTrans.pointwiseInverseCounitModIso
    (componentStrongTrans t P Q e) (componentEquivalence t P Q e)
    (componentEquivalence_hom t P Q e)).hom.as.app t = e.counit.hom
  rw [Pseudofunctor.StrongTrans.pointwiseInverseCounitModIso_hom_app]
  change (Iso.refl (e.inv ≫ e.hom) ≪≫ e.counit).hom = e.counit.hom
  rw [Iso.refl_trans]

/-- Evaluating the full constructed equivalence recovers all four supplied
adjoint fields; the triangle proof is propositionally irrelevant. -/
theorem equivalenceOfComponent_appEquiv_point (P Q : T ⥤ᵖ C)
    (e : Bicategory.Equivalence (P.obj t) (Q.obj t)) :
    Bicategory.Equivalence.appEquiv (equivalenceOfComponent t P Q e) t = e := by
  let d := Bicategory.Equivalence.appEquiv (equivalenceOfComponent t P Q e) t
  have hHom : d.hom = e.hom := equivalenceOfComponent_hom_app_point t P Q e
  have hInv : d.inv = e.inv := equivalenceOfComponent_inv_app_point t P Q e
  have hUnit : HEq d.unit e.unit := heq_of_eq (equivalenceOfComponent_unit_app_point t P Q e)
  have hCounit : HEq d.counit e.counit :=
    heq_of_eq (equivalenceOfComponent_counit_app_point t P Q e)
  exact Bicategory.Equivalence.eq_of_fields d e hHom hInv hUnit hCounit

end CategoryTheory.Pseudofunctor.SingletonSource
