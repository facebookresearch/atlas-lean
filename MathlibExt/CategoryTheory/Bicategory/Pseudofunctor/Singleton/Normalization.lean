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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Normalize.Prove

/-!
# Normalization over a singleton bicategory

A weak pseudofunctor from a bicategory with one object, one morphism between
each pair of objects, and one two-cell between each pair of parallel morphisms
is adjoint equivalent to the canonical constant at a chosen source point.
The comparison retains its actual identity constraint and source transports.
The inverse, unit, and counit come from the specified identity adjunction.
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

omit [Subsingleton T] in
/-- The original weak unit composition comparison is determined by its
original mapId via the pseudofunctor right-unit coherence law. -/
theorem unit_mapComp_hom (I : T ⥤ᵖ C) :
    (I.mapComp (𝟙 t) (𝟙 t)).hom =
      eqToHom (congrArg I.map (Subsingleton.elim (𝟙 t ≫ 𝟙 t) (𝟙 t))) ≫
        (ρ_ (I.map (𝟙 t))).inv ≫ I.map (𝟙 t) ◁ (I.mapId t).inv := by
  let e : t ⟶ t := 𝟙 t
  let he : e ≫ e = e := Subsingleton.elim _ _
  let E : I.map (e ≫ e) ≅ I.map e := eqToIso (congrArg I.map he)
  let K := I.mapComp e e
  let V := Bicategory.whiskerLeftIso (I.map e) (I.mapId t)
  let R := ρ_ (I.map e)
  have hWhole : K.hom ≫ V.hom ≫ R.hom = E.hom := by
    have h := I.map₂_right_unitor e
    have hr : (ρ_ e).hom = eqToHom he := Subsingleton.elim _ _
    calc
      _ = I.map₂ (ρ_ e).hom := h.symm
      _ = I.map₂ (eqToHom he) := congrArg I.map₂ hr
      _ = E.hom := I.toPrelaxFunctor.map₂_eqToHom _ _ he
  have hBeforeRightUnitor : K.hom ≫ V.hom = E.hom ≫ R.inv := by
    apply (cancel_mono R.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hWhole
  have hResult : K.hom = E.hom ≫ R.inv ≫ V.inv := by
    apply (cancel_mono V.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hBeforeRightUnitor
  exact hResult

omit [∀ (a b : T), Subsingleton (a ⟶ b)] [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The pointwise comparison uses the identity at the actual unit object. -/
def normalizationPointwiseEquivalence (I : T ⥤ᵖ C) (a : T) :
    Bicategory.Equivalence (I.obj a) ((Pseudofunctor.constant T (I.obj t)).obj a) := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  exact Bicategory.Equivalence.id (I.obj t)

/-- The normalization square transports the unique arrow to the selected source identity. -/
def normalizationNaturality (I : T ⥤ᵖ C) {a b : T} (f : a ⟶ b) :
    I.map f ≫ (normalizationPointwiseEquivalence t I b).hom ≅
      (normalizationPointwiseEquivalence t I a).hom ≫
        (Pseudofunctor.constant T (I.obj t)).map f := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  have hb : b = t := Subsingleton.elim _ _
  subst b
  have hf : f = 𝟙 t := Subsingleton.elim _ _
  subst f
  exact ρ_ (I.map (𝟙 t)) ≪≫ I.mapId t ≪≫ (λ_ (𝟙 (I.obj t))).symm

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Its component at any endomorphism retains the necessary source transport. -/
theorem normalizationNaturality_point (I : T ⥤ᵖ C) (f : t ⟶ t) :
    normalizationNaturality t I f =
      whiskerRightIso (eqToIso (congrArg I.map (Subsingleton.elim f (𝟙 t))))
          (𝟙 (I.obj t)) ≪≫
        ρ_ (I.map (𝟙 t)) ≪≫ I.mapId t ≪≫ (λ_ (𝟙 (I.obj t))).symm := by
  have hf : f = 𝟙 t := Subsingleton.elim _ _
  subst f
  apply Iso.ext
  simp only [normalizationNaturality, eqToIso_refl]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Category.id_comp]
  rfl

/-- The full source weak unit comparison. Its one-cell naturality keeps the
actual mapId of the given unit pseudofunctor. -/
def normalizationStrongTrans (I : T ⥤ᵖ C) :
    I ⟶ Pseudofunctor.constant T (I.obj t) where
  app a := (normalizationPointwiseEquivalence t I a).hom
  naturality := normalizationNaturality t I
  naturality_naturality {a b} {f g} η := by
    have ha : a = t := Subsingleton.elim _ _
    subst a
    have hb : b = t := Subsingleton.elim _ _
    subst b
    have hf : f = 𝟙 t := Subsingleton.elim _ _
    have hg : g = 𝟙 t := Subsingleton.elim _ _
    subst f
    subst g
    have hη : η = 𝟙 (𝟙 t) := Subsingleton.elim _ _
    subst η
    simp only [PrelaxFunctor.map₂_id, Pseudofunctor.constant_map]
    change
      ((𝟙 (I.map (𝟙 t))) ▷ 𝟙 (I.obj t)) ≫
          (ρ_ (I.map (𝟙 t)) ≪≫ I.mapId t ≪≫
            (λ_ (𝟙 (I.obj t))).symm).hom =
        (ρ_ (I.map (𝟙 t)) ≪≫ I.mapId t ≪≫
          (λ_ (𝟙 (I.obj t))).symm).hom ≫
            (𝟙 (I.obj t) ◁ 𝟙 (𝟙 (I.obj t)))
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  naturality_id a := by
    have ha : a = t := Subsingleton.elim _ _
    subst a
    simp only [normalizationNaturality, normalizationPointwiseEquivalence,
      Pseudofunctor.constant_mapId, Iso.refl_hom]
    with_unfolding_all bicat_normalize!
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
      (normalizationNaturality t I (𝟙 t ≫ 𝟙 t)).hom ≫
          (𝟙 (I.obj t) ◁ ((Pseudofunctor.constant T (I.obj t)).mapComp (𝟙 t) (𝟙 t)).hom) =
        ((I.mapComp (𝟙 t) (𝟙 t)).hom ▷ 𝟙 (I.obj t)) ≫
          (α_ (I.map (𝟙 t)) (I.map (𝟙 t)) (𝟙 (I.obj t))).hom ≫
            (I.map (𝟙 t) ◁ (normalizationNaturality t I (𝟙 t)).hom) ≫
              (α_ (I.map (𝟙 t)) (𝟙 (I.obj t)) (𝟙 (I.obj t))).inv ≫
                ((normalizationNaturality t I (𝟙 t)).hom ▷ 𝟙 (I.obj t)) ≫
                  (α_ (𝟙 (I.obj t)) (𝟙 (I.obj t)) (𝟙 (I.obj t))).hom
    rw [normalizationNaturality_point, Pseudofunctor.constant_mapComp]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      normalizationNaturality, normalizationPointwiseEquivalence]
    rw [unit_mapComp_hom t I]
    let J := I.map (𝟙 t)
    let i := 𝟙 (I.obj t)
    let M := I.mapId t
    let E := eqToHom (congrArg I.map (Subsingleton.elim (𝟙 t ≫ 𝟙 t) (𝟙 t)))
    let N := ρ_ J ≪≫ M ≪≫ (λ_ i).symm
    have hScalar :
        N.hom ≫ i ◁ (ρ_ i).inv =
          (ρ_ J).inv ▷ i ≫ (J ◁ M.inv) ▷ i ≫
            (α_ J J i).hom ≫ J ◁ N.hom ≫ (α_ J i i).inv ≫
              N.hom ▷ i ≫ (α_ i i i).hom := by
      simp only [N, Iso.trans_hom, Iso.symm_hom]
      bicat_normalize
    with_unfolding_all change
      ((E ▷ i) ≫ N.hom) ≫ (i ◁ (ρ_ i).inv) =
        ((E ≫ (ρ_ J).inv ≫ (J ◁ M.inv)) ▷ i) ≫
          (α_ J J i).hom ≫ (J ◁ N.hom) ≫ (α_ J i i).inv ≫
            (N.hom ▷ i) ≫ (α_ i i i).hom
    calc
      ((E ▷ i) ≫ N.hom) ≫ (i ◁ (ρ_ i).inv) =
          (E ▷ i) ≫ (N.hom ≫ i ◁ (ρ_ i).inv) := Category.assoc _ _ _
      _ = (E ▷ i) ≫
          ((ρ_ J).inv ▷ i ≫ (J ◁ M.inv) ▷ i ≫
            (α_ J J i).hom ≫ J ◁ N.hom ≫ (α_ J i i).inv ≫
              N.hom ▷ i ≫ (α_ i i i).hom) := congrArg (fun z => (E ▷ i) ≫ z) hScalar
      _ = _ := by
        rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
        simp only [Category.assoc]

/-- The comparison component is literally the identity at the actual unit object. -/
@[simp] theorem normalizationStrongTrans_app_point (I : T ⥤ᵖ C) :
    (normalizationStrongTrans t I).app t = 𝟙 (I.obj t) := rfl

/-- Exact original-unit naturality at the unique source arrow. -/
@[simp] theorem normalizationStrongTrans_naturality_point (I : T ⥤ᵖ C) :
    (normalizationStrongTrans t I).naturality (𝟙 t) =
      ρ_ (I.map (𝟙 t)) ≪≫ I.mapId t ≪≫
        (λ_ (𝟙 (I.obj t))).symm := rfl

/-- The pointwise chosen hom is the actual component of the strong comparison. -/
theorem normalizationPointwiseEquivalence_hom
    (I : T ⥤ᵖ C) (a : T) :
    (normalizationPointwiseEquivalence t I a).hom =
      (normalizationStrongTrans t I).app a := by
  have ha : a = t := Subsingleton.elim _ _
  subst a
  rfl

/-- The genuine adjoint equivalence of unit pseudofunctors, with inverse
naturality, unit/counit modifications and both native triangle laws. -/
def normalizationEquivalence (I : T ⥤ᵖ C) :
    Bicategory.Equivalence I (Pseudofunctor.constant T (I.obj t)) :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence
    (normalizationStrongTrans t I) (normalizationPointwiseEquivalence t I)
    (normalizationPointwiseEquivalence_hom t I)

/-- The forward comparison of the assembled equivalence is the original chosen comparison. -/
@[simp] theorem normalizationEquivalence_hom (I : T ⥤ᵖ C) :
    (normalizationEquivalence t I).hom = normalizationStrongTrans t I := rfl

/-- The forward component is the actual identity at the chosen object. -/
@[simp] theorem normalizationEquivalence_hom_app_point (I : T ⥤ᵖ C) :
    (normalizationEquivalence t I).hom.app t = 𝟙 (I.obj t) := rfl

/-- The chosen inverse retains the same identity component. -/
@[simp] theorem normalizationEquivalence_inv_app_point (I : T ⥤ᵖ C) :
    (normalizationEquivalence t I).inv.app t = 𝟙 (I.obj t) := by
  change (Pseudofunctor.StrongTrans.pointwiseInverse
    (normalizationStrongTrans t I) (normalizationPointwiseEquivalence t I)
    (normalizationPointwiseEquivalence_hom t I)).app t = 𝟙 (I.obj t)
  rw [Pseudofunctor.StrongTrans.pointwiseInverse_app]
  rfl

/-- The full unit modification evaluates to the original inverse right unitor. -/
theorem normalizationEquivalence_unit_app_point (I : T ⥤ᵖ C) :
    Pseudofunctor.modIsoApp (normalizationEquivalence t I).unit t =
      (ρ_ (𝟙 (I.obj t))).symm := by
  apply Iso.ext
  change (Pseudofunctor.StrongTrans.pointwiseInverseUnitModIso
    (normalizationStrongTrans t I) (normalizationPointwiseEquivalence t I)
    (normalizationPointwiseEquivalence_hom t I)).hom.as.app t = (ρ_ (𝟙 (I.obj t))).inv
  rw [Pseudofunctor.StrongTrans.pointwiseInverseUnitModIso_hom_app]
  change ((ρ_ (𝟙 (I.obj t))).symm ≪≫ Iso.refl _).hom = (ρ_ (𝟙 (I.obj t))).inv
  rw [Iso.trans_refl]
  rfl

/-- The full counit modification evaluates to the original right unitor. -/
theorem normalizationEquivalence_counit_app_point (I : T ⥤ᵖ C) :
    Pseudofunctor.modIsoApp (normalizationEquivalence t I).counit t =
      ρ_ (𝟙 (I.obj t)) := by
  apply Iso.ext
  change (Pseudofunctor.StrongTrans.pointwiseInverseCounitModIso
    (normalizationStrongTrans t I) (normalizationPointwiseEquivalence t I)
    (normalizationPointwiseEquivalence_hom t I)).hom.as.app t = (ρ_ (𝟙 (I.obj t))).hom
  rw [Pseudofunctor.StrongTrans.pointwiseInverseCounitModIso_hom_app]
  change (Iso.refl _ ≪≫ ρ_ (𝟙 (I.obj t))).hom = (ρ_ (𝟙 (I.obj t))).hom
  rw [Iso.refl_trans]

end CategoryTheory.Pseudofunctor.SingletonSource
