/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageComposition

/-!
# Coherence of small étale base change and sheaf images

Base-change functors have identity and composition comparisons given by pullback isomorphisms.
These satisfy the left and right unit equations and associativity. Precomposition gives the
corresponding direct-image coherence, and adjunction mates give inverse-image coherence.

The unit and counit of inverse image commute with the identity and composition comparisons.
Equality of a chosen scheme composite with `f ≫ g` is handled by the associated functor
equality isomorphism. All sheaves use coefficient universe `max u w`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
universe u w

namespace AlgebraicGeometry.Scheme.DerivedSections

/-- Base change comparison for an identified composite.

For `fg = f ≫ g`, the pullback composition isomorphism gives `baseChange fg ≅ baseChange g ⋙
baseChange f`. -/
def smallEtaleBaseChangeCompTo {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) :
    smallEtaleBaseChange fg ≅ smallEtaleBaseChange g ⋙ smallEtaleBaseChange f := by
  let P : MorphismProperty Scheme.{u} := @AlgebraicGeometry.Etale.{u}
  let Q : MorphismProperty Scheme.{u} := ⊤
  change MorphismProperty.Over.pullback (T := Scheme.{u}) P Q fg ≅
    MorphismProperty.Over.pullback (T := Scheme.{u}) P Q g ⋙
      MorphismProperty.Over.pullback (T := Scheme.{u}) P Q f
  exact MorphismProperty.Over.pullbackComp (T := Scheme.{u}) (P := P) (Q := Q) f g fg hfg

/-- Identity base change comparison has the pullback projection.

The underlying scheme map of the forward base-change identity component is the first pullback
projection. -/
theorem smallEtaleBaseChangeId_hom_app_left (X : Scheme.{u}) (U : X.Etale) :
    ((smallEtaleBaseChangeId X).hom.app U).left = pullback.fst U.hom (𝟙 X) := by
  rfl

@[reassoc]
private lemma baseChangeCompTo_inv_fst {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g) (U : Z.Etale) :
    ((smallEtaleBaseChangeCompTo f g fg hfg).inv.app U).left ≫ pullback.fst U.hom fg =
      pullback.fst (pullback.snd U.hom g) f ≫ pullback.fst U.hom g := by
  change (pullback.congrHom rfl hfg ≪≫ (pullbackLeftPullbackSndIso U.hom g f).symm).inv ≫
      pullback.fst U.hom fg = _
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullback.congrHom_inv, pullback.map,
    pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]

@[reassoc]
private lemma baseChangeCompTo_inv_snd {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g) (U : Z.Etale) :
    ((smallEtaleBaseChangeCompTo f g fg hfg).inv.app U).left ≫ pullback.snd U.hom fg =
      pullback.snd (pullback.snd U.hom g) f := by
  change (pullback.congrHom rfl hfg ≪≫ (pullbackLeftPullbackSndIso U.hom g f).symm).inv ≫
      pullback.snd U.hom fg = _
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, pullback.congrHom_inv, pullback.map,
    pullback.lift_snd, Category.comp_id, pullbackLeftPullbackSndIso_hom_snd]

@[reassoc]
private lemma baseChange_map_fst {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Etale} (g : U ⟶ V) :
    ((smallEtaleBaseChange f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := by
  change pullback.lift (pullback.fst U.hom f ≫ g.left) (pullback.snd U.hom f)
      (by simp [pullback.condition]) ≫ pullback.fst V.hom f = _
  exact pullback.lift_fst _ _ _

@[reassoc]
private lemma baseChange_map_snd {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Etale} (g : U ⟶ V) :
    ((smallEtaleBaseChange f).map g).left ≫ pullback.snd V.hom f =
      pullback.snd U.hom f := by
  change pullback.lift (pullback.fst U.hom f ≫ g.left) (pullback.snd U.hom f)
      (by simp [pullback.condition]) ≫ pullback.snd V.hom f = _
  exact pullback.lift_snd _ _ _

private lemma baseChangeComp_eq_compTo {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleBaseChangeComp f g = smallEtaleBaseChangeCompTo f g (f ≫ g) rfl := rfl

/-- Base change composition with a right identity has its unitor.

The inverse identified-composite comparison for `f ≫ 𝟙` is the base-change identity comparison
whiskered with base change along `f`, followed by the appropriate functor unitor. -/
theorem smallEtaleBaseChange_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleBaseChangeCompTo f (𝟙 Y) f (Category.comp_id f).symm).symm =
      Functor.isoWhiskerRight (smallEtaleBaseChangeId Y) (smallEtaleBaseChange f) ≪≫
        Functor.leftUnitor (smallEtaleBaseChange f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply MorphismProperty.Over.Hom.ext
  change ((smallEtaleBaseChangeCompTo f (𝟙 Y) f (Category.comp_id f).symm).inv.app U).left =
    ((smallEtaleBaseChange f).map ((smallEtaleBaseChangeId Y).hom.app U)).left ≫ 𝟙 _
  suffices h :
      ((smallEtaleBaseChangeCompTo f (𝟙 Y) f (Category.comp_id f).symm).inv.app U).left =
        ((smallEtaleBaseChange f).map ((smallEtaleBaseChangeId Y).hom.app U)).left by
    exact h.trans (Category.comp_id _).symm
  apply pullback.hom_ext
  · exact (baseChangeCompTo_inv_fst f (𝟙 Y) f (Category.comp_id f).symm U).trans
      (baseChange_map_fst f ((smallEtaleBaseChangeId Y).hom.app U)).symm
  · exact (baseChangeCompTo_inv_snd f (𝟙 Y) f (Category.comp_id f).symm U).trans
      (baseChange_map_snd f ((smallEtaleBaseChangeId Y).hom.app U)).symm

/-- Base change composition with a left identity has its unitor.

The inverse identified-composite comparison for `𝟙 ≫ f` is the whiskered base-change identity
comparison followed by the appropriate functor unitor. -/
theorem smallEtaleBaseChange_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtaleBaseChangeCompTo (𝟙 X) f f (Category.id_comp f).symm).symm =
      Functor.isoWhiskerLeft (smallEtaleBaseChange f) (smallEtaleBaseChangeId X) ≪≫
        Functor.rightUnitor (smallEtaleBaseChange f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply MorphismProperty.Over.Hom.ext
  change ((smallEtaleBaseChangeCompTo (𝟙 X) f f (Category.id_comp f).symm).inv.app U).left =
    ((smallEtaleBaseChangeId X).hom.app ((smallEtaleBaseChange f).obj U)).left ≫ 𝟙 _
  suffices h :
      ((smallEtaleBaseChangeCompTo (𝟙 X) f f (Category.id_comp f).symm).inv.app U).left =
        ((smallEtaleBaseChangeId X).hom.app ((smallEtaleBaseChange f).obj U)).left by
    exact h.trans (Category.comp_id _).symm
  apply pullback.hom_ext
  · exact (baseChangeCompTo_inv_fst (𝟙 X) f f (Category.id_comp f).symm U).trans
      (congrArg (fun a => a ≫ pullback.fst U.hom f)
        (smallEtaleBaseChangeId_hom_app_left X ((smallEtaleBaseChange f).obj U))).symm
  · exact (baseChangeCompTo_inv_snd (𝟙 X) f f (Category.id_comp f).symm U).trans
      (((Category.comp_id _).symm.trans
        (pullback.condition (f := pullback.snd U.hom f) (g := 𝟙 X)).symm).trans
        (congrArg (fun a => a ≫ pullback.snd U.hom f)
          (smallEtaleBaseChangeId_hom_app_left X ((smallEtaleBaseChange f).obj U))).symm)

/-- Base change composition comparisons are associative.

The two pullback-comparison paths for three composable scheme maps agree after the functor
associator and the equality of the scheme composites. -/
theorem smallEtaleBaseChange_assoc {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    smallEtaleBaseChangeCompTo f (g ≫ h) (f ≫ g ≫ h) rfl ≪≫
        Functor.isoWhiskerRight (smallEtaleBaseChangeComp g h) (smallEtaleBaseChange f) ≪≫
        Functor.associator (smallEtaleBaseChange h) (smallEtaleBaseChange g)
          (smallEtaleBaseChange f) =
      smallEtaleBaseChangeCompTo (f ≫ g) h (f ≫ g ≫ h) (Category.assoc f g h).symm ≪≫
        Functor.isoWhiskerLeft (smallEtaleBaseChange h) (smallEtaleBaseChangeComp f g) := by
  apply Iso.ext_inv
  apply NatTrans.ext
  funext U
  apply MorphismProperty.Over.Hom.ext
  change
    ((smallEtaleBaseChange f).map ((smallEtaleBaseChangeComp g h).inv.app U)).left ≫
        ((smallEtaleBaseChangeCompTo f (g ≫ h) (f ≫ g ≫ h) rfl).inv.app U).left =
      ((smallEtaleBaseChangeComp f g).inv.app ((smallEtaleBaseChange h).obj U)).left ≫
        ((smallEtaleBaseChangeCompTo (f ≫ g) h (f ≫ g ≫ h)
          (Category.assoc f g h).symm).inv.app U).left
  let a := (smallEtaleBaseChangeComp g h).inv.app U
  let A := ((smallEtaleBaseChange f).map a).left
  let B := ((smallEtaleBaseChangeCompTo f (g ≫ h) (f ≫ g ≫ h) rfl).inv.app U).left
  let C := ((smallEtaleBaseChangeComp f g).inv.app ((smallEtaleBaseChange h).obj U)).left
  let D := ((smallEtaleBaseChangeCompTo (f ≫ g) h (f ≫ g ≫ h)
    (Category.assoc f g h).symm).inv.app U).left
  have hAf : A ≫ pullback.fst (pullback.snd U.hom (g ≫ h)) f =
      pullback.fst (pullback.snd (pullback.snd U.hom h) g) f ≫ a.left :=
    baseChange_map_fst f a
  have hBf : B ≫ pullback.fst U.hom (f ≫ g ≫ h) =
      pullback.fst (pullback.snd U.hom (g ≫ h)) f ≫ pullback.fst U.hom (g ≫ h) :=
    baseChangeCompTo_inv_fst f (g ≫ h) (f ≫ g ≫ h) rfl U
  have haf : a.left ≫ pullback.fst U.hom (g ≫ h) =
      pullback.fst (pullback.snd U.hom h) g ≫ pullback.fst U.hom h :=
    baseChangeCompTo_inv_fst g h (g ≫ h) rfl U
  have hCf : C ≫ pullback.fst (pullback.snd U.hom h) (f ≫ g) =
      pullback.fst (pullback.snd (pullback.snd U.hom h) g) f ≫
        pullback.fst (pullback.snd U.hom h) g :=
    baseChangeCompTo_inv_fst f g (f ≫ g) rfl ((smallEtaleBaseChange h).obj U)
  have hDf : D ≫ pullback.fst U.hom (f ≫ g ≫ h) =
      pullback.fst (pullback.snd U.hom h) (f ≫ g) ≫ pullback.fst U.hom h :=
    baseChangeCompTo_inv_fst (f ≫ g) h (f ≫ g ≫ h) (Category.assoc f g h).symm U
  have hAs : A ≫ pullback.snd (pullback.snd U.hom (g ≫ h)) f =
      pullback.snd (pullback.snd (pullback.snd U.hom h) g) f :=
    baseChange_map_snd f a
  have hBs : B ≫ pullback.snd U.hom (f ≫ g ≫ h) =
      pullback.snd (pullback.snd U.hom (g ≫ h)) f :=
    baseChangeCompTo_inv_snd f (g ≫ h) (f ≫ g ≫ h) rfl U
  have hCs : C ≫ pullback.snd (pullback.snd U.hom h) (f ≫ g) =
      pullback.snd (pullback.snd (pullback.snd U.hom h) g) f :=
    baseChangeCompTo_inv_snd f g (f ≫ g) rfl ((smallEtaleBaseChange h).obj U)
  have hDs : D ≫ pullback.snd U.hom (f ≫ g ≫ h) =
      pullback.snd (pullback.snd U.hom h) (f ≫ g) :=
    baseChangeCompTo_inv_snd (f ≫ g) h (f ≫ g ≫ h) (Category.assoc f g h).symm U
  change A ≫ B = C ≫ D
  apply pullback.hom_ext
  · calc
      (A ≫ B) ≫ pullback.fst U.hom (f ≫ g ≫ h) =
          A ≫ (B ≫ pullback.fst U.hom (f ≫ g ≫ h)) := Category.assoc _ _ _
      _ = A ≫ (pullback.fst (pullback.snd U.hom (g ≫ h)) f ≫
          pullback.fst U.hom (g ≫ h)) := congrArg (fun e => A ≫ e) hBf
      _ = (A ≫ pullback.fst (pullback.snd U.hom (g ≫ h)) f) ≫
          pullback.fst U.hom (g ≫ h) := (Category.assoc _ _ _).symm
      _ = (pullback.fst (pullback.snd (pullback.snd U.hom h) g) f ≫ a.left) ≫
          pullback.fst U.hom (g ≫ h) := by
        exact congrArg (fun e :
          pullback (pullback.snd (pullback.snd U.hom h) g) f ⟶ pullback U.hom (g ≫ h) =>
            e ≫ pullback.fst U.hom (g ≫ h)) hAf
      _ = pullback.fst (pullback.snd (pullback.snd U.hom h) g) f ≫
          (a.left ≫ pullback.fst U.hom (g ≫ h)) := Category.assoc _ _ _
      _ = pullback.fst (pullback.snd (pullback.snd U.hom h) g) f ≫
          (pullback.fst (pullback.snd U.hom h) g ≫ pullback.fst U.hom h) :=
        congrArg (fun e => _ ≫ e) haf
      _ = (C ≫ pullback.fst (pullback.snd U.hom h) (f ≫ g)) ≫
          pullback.fst U.hom h :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun e => e ≫ _) hCf).symm
      _ = C ≫ (pullback.fst (pullback.snd U.hom h) (f ≫ g) ≫
          pullback.fst U.hom h) := Category.assoc _ _ _
      _ = C ≫ (D ≫ pullback.fst U.hom (f ≫ g ≫ h)) :=
        (congrArg (fun e => C ≫ e) hDf).symm
      _ = (C ≫ D) ≫ pullback.fst U.hom (f ≫ g ≫ h) := (Category.assoc _ _ _).symm
  · exact ((Category.assoc _ _ _).trans
      ((congrArg (fun e => A ≫ e) hBs).trans hAs)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun e => C ≫ e) hDs).trans hCs)).symm


/-- Equal scheme maps have equal direct image coordinates.

An equality of scheme morphisms gives the natural equality isomorphism between their direct-
image functors. -/
def smallEtaleDirectImageCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    smallEtaleDirectImage.{u, max u w} f ≅ smallEtaleDirectImage.{u, max u w} g :=
  eqToIso (congrArg (fun a => smallEtaleDirectImage.{u, max u w} a) h)

/-- Equal scheme maps have equal inverse image coordinates.

An equality of scheme morphisms gives the natural equality isomorphism between their inverse-
image functors. -/
def smallEtaleInverseImageCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    smallEtaleInverseImage.{u, w} f ≅ smallEtaleInverseImage.{u, w} g :=
  eqToIso (congrArg (fun a => smallEtaleInverseImage.{u, w} a) h)

/-- Direct image composition for an identified scheme composite.

For `fg = f ≫ g`, the composition comparison gives `f_* ⋙ g_* ≅ fg_*`. -/
def smallEtaleDirectImageCompTo {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) :
    smallEtaleDirectImage.{u, max u w} f ⋙ smallEtaleDirectImage.{u, max u w} g ≅
      smallEtaleDirectImage.{u, max u w} fg := by
  let : (smallEtaleBaseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleBaseChange_isContinuous f
  let : (smallEtaleBaseChange g).IsContinuous Z.smallEtaleTopology Y.smallEtaleTopology :=
    smallEtaleBaseChange_isContinuous g
  let : (smallEtaleBaseChange fg).IsContinuous Z.smallEtaleTopology X.smallEtaleTopology :=
    smallEtaleBaseChange_isContinuous fg
  exact Functor.sheafPushforwardContinuousComp' (smallEtaleBaseChangeCompTo f g fg hfg).symm
    AddCommGrpCat.{max u w} Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology

/-- Inverse image composition for an identified scheme composite.

For `fg = f ≫ g`, the adjunction comparison gives `g^* ⋙ f^* ≅ fg^*`. -/
def smallEtaleInverseImageCompTo {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) :
    smallEtaleInverseImage.{u, w} g ⋙ smallEtaleInverseImage.{u, w} f ≅
      smallEtaleInverseImage.{u, w} fg :=
  Adjunction.leftAdjointCompIso (smallEtaleInverseImageAdjunction.{u, w} g)
    (smallEtaleInverseImageAdjunction.{u, w} f)
    (smallEtaleInverseImageAdjunction.{u, w} fg)
    (smallEtaleDirectImageCompTo.{u, w} f g fg hfg)

/-- Identified direct image composition factors through the canonical comparison.

The comparison for `fg` is the usual composition isomorphism followed by equality transport
from `f ≫ g` to `fg`. -/
theorem smallEtaleDirectImageCompTo_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) :
    smallEtaleDirectImageCompTo.{u, w} f g fg hfg =
      smallEtaleDirectImageCompIso.{u, w} f g ≪≫ smallEtaleDirectImageCongr.{u, w} hfg.symm := by
  subst fg
  simp only [smallEtaleDirectImageCongr, eqToIso_refl, Iso.trans_refl]
  rfl

/-- Identified inverse image composition factors through the canonical comparison.

The inverse-image comparison for `fg` is the usual composition isomorphism followed by
equality transport to `fg`. -/
theorem smallEtaleInverseImageCompTo_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (fg : X ⟶ Z) (hfg : fg = f ≫ g) :
    smallEtaleInverseImageCompTo.{u, w} f g fg hfg =
      smallEtaleInverseImageCompIso.{u, w} f g ≪≫ smallEtaleInverseImageCongr.{u, w} hfg.symm := by
  subst fg
  simp only [smallEtaleInverseImageCongr, eqToIso_refl, Iso.trans_refl]
  rfl

/-- Identified direct image comparison acts by base change restriction.

Its section component is restriction along the forward identified-composite base-change
isomorphism. -/
theorem smallEtaleDirectImageCompTo_hom_app_hom_app {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g)
    (Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (U : Z.Etaleᵒᵖ) :
    ((smallEtaleDirectImageCompTo.{u, w} f g fg hfg).hom.app Q).hom.app U =
      Q.obj.map ((smallEtaleBaseChangeCompTo f g fg hfg).hom.app U.unop).op := by
  let a : Q.obj.obj (op ((smallEtaleBaseChange g ⋙ smallEtaleBaseChange f).obj U.unop)) ⟶
      Q.obj.obj (op ((smallEtaleBaseChange fg).obj U.unop)) :=
    Q.obj.map ((smallEtaleBaseChangeCompTo f g fg hfg).hom.app U.unop).op
  change 𝟙 _ ≫ a = a
  exact Category.id_comp a

/-- Direct image identity comparison acts by inverse base change restriction.

Its section component is restriction along the inverse base-change identity isomorphism. -/
theorem smallEtaleDirectImageIdIso_hom_app_hom_app (X : Scheme.{u})
    (Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (U : X.Etaleᵒᵖ) :
    ((smallEtaleDirectImageIdIso.{u, w} X).hom.app Q).hom.app U =
      Q.obj.map ((smallEtaleBaseChangeId X).inv.app U.unop).op := by
  let a : Q.obj.obj (op ((smallEtaleBaseChange (𝟙 X)).obj U.unop)) ⟶
      Q.obj.obj U := Q.obj.map ((smallEtaleBaseChangeId X).inv.app U.unop).op
  change a ≫ 𝟙 _ = a
  exact Category.comp_id a

/-- Direct image right identity comparison is its unitor path.

Composition of direct image with identity direct image agrees with the whiskered identity
comparison and the right functor unitor. -/
theorem smallEtaleDirectImage_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleDirectImageCompTo.{u, w} f (𝟙 Y) f (Category.comp_id f).symm =
      Functor.isoWhiskerLeft (smallEtaleDirectImage.{u, max u w} f)
          (smallEtaleDirectImageIdIso.{u, w} Y) ≪≫
        Functor.rightUnitor (smallEtaleDirectImage.{u, max u w} f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}).map_injective
  apply NatTrans.ext
  funext U
  have hb := congrArg (fun e => e.inv.app U.unop) (smallEtaleBaseChange_comp_id f)
  have hcomponent : (smallEtaleBaseChangeCompTo f (𝟙 Y) f (Category.comp_id f).symm).hom.app
      U.unop = (smallEtaleBaseChange f).map ((smallEtaleBaseChangeId Y).inv.app U.unop) := by
    simpa only [Iso.symm_inv, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Functor.leftUnitor_inv_app, Category.id_comp] using hb
  change Q.obj.map
      ((smallEtaleBaseChangeCompTo f (𝟙 Y) f (Category.comp_id f).symm).hom.app U.unop).op =
    Q.obj.map ((smallEtaleBaseChange f).map ((smallEtaleBaseChangeId Y).inv.app U.unop)).op
  exact congrArg (fun g => Q.obj.map g.op) hcomponent

/-- Direct image left identity comparison is its unitor path.

Identity direct image composed before direct image agrees with the whiskered identity
comparison and the left functor unitor. -/
theorem smallEtaleDirectImage_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleDirectImageCompTo.{u, w} (𝟙 X) f f (Category.id_comp f).symm =
      Functor.isoWhiskerRight (smallEtaleDirectImageIdIso.{u, w} X)
          (smallEtaleDirectImage.{u, max u w} f) ≪≫
        Functor.leftUnitor (smallEtaleDirectImage.{u, max u w} f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}).map_injective
  apply NatTrans.ext
  funext U
  have hb := congrArg (fun e => e.inv.app U.unop) (smallEtaleBaseChange_id_comp f)
  have hcomponent : (smallEtaleBaseChangeCompTo (𝟙 X) f f (Category.id_comp f).symm).hom.app
      U.unop = (smallEtaleBaseChangeId X).inv.app ((smallEtaleBaseChange f).obj U.unop) := by
    simpa only [Iso.symm_inv, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.rightUnitor_inv_app, Category.id_comp] using hb
  change Q.obj.map
      ((smallEtaleBaseChangeCompTo (𝟙 X) f f (Category.id_comp f).symm).hom.app U.unop).op =
    Q.obj.map ((smallEtaleBaseChangeId X).inv.app ((smallEtaleBaseChange f).obj U.unop)).op
  exact congrArg (fun g => Q.obj.map g.op) hcomponent

/-- Direct image composition comparisons satisfy associativity.

The two comparison paths for three successive direct images agree with the functor associator
and scheme-composition equality. -/
theorem smallEtaleDirectImage_assoc {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    Functor.isoWhiskerLeft (smallEtaleDirectImage.{u, max u w} f)
        (smallEtaleDirectImageCompTo.{u, w} g h (g ≫ h) rfl) ≪≫
        smallEtaleDirectImageCompTo.{u, w} f (g ≫ h) (f ≫ g ≫ h) rfl =
      (Functor.associator (smallEtaleDirectImage.{u, max u w} f)
          (smallEtaleDirectImage.{u, max u w} g)
          (smallEtaleDirectImage.{u, max u w} h)).symm ≪≫
        Functor.isoWhiskerRight (smallEtaleDirectImageCompTo.{u, w} f g (f ≫ g) rfl)
          (smallEtaleDirectImage.{u, max u w} h) ≪≫
        smallEtaleDirectImageCompTo.{u, w} (f ≫ g) h (f ≫ g ≫ h)
          (Category.assoc f g h).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext Q
  apply (sheafToPresheaf T.smallEtaleTopology AddCommGrpCat.{max u w}).map_injective
  apply NatTrans.ext
  funext U
  have hb := congrArg (fun e => e.hom.app U.unop) (smallEtaleBaseChange_assoc f g h)
  have hcomponent :
      (smallEtaleBaseChangeCompTo f (g ≫ h) (f ≫ g ≫ h) rfl).hom.app U.unop ≫
        (smallEtaleBaseChange f).map ((smallEtaleBaseChangeComp g h).hom.app U.unop) =
    (smallEtaleBaseChangeCompTo (f ≫ g) h (f ≫ g ≫ h)
        (Category.assoc f g h).symm).hom.app U.unop ≫
      (smallEtaleBaseChangeComp f g).hom.app ((smallEtaleBaseChange h).obj U.unop) := by
    simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.comp_id] using hb
  change Q.obj.map
      ((smallEtaleBaseChange f).map ((smallEtaleBaseChangeComp g h).hom.app U.unop)).op ≫
        Q.obj.map ((smallEtaleBaseChangeCompTo f (g ≫ h) (f ≫ g ≫ h) rfl).hom.app U.unop).op =
    𝟙 _ ≫ Q.obj.map
      ((smallEtaleBaseChangeComp f g).hom.app ((smallEtaleBaseChange h).obj U.unop)).op ≫
        Q.obj.map ((smallEtaleBaseChangeCompTo (f ≫ g) h (f ≫ g ≫ h)
          (Category.assoc f g h).symm).hom.app U.unop).op
  rw [Category.id_comp]
  simpa only [op_comp, Functor.map_comp] using
    congrArg (fun e => Q.obj.map e.op) hcomponent

/-- Inverse image right scheme identity comparison is its unitor path.

The comparison for `f ≫ 𝟙` agrees with the whiskered identity inverse-image comparison and the
left functor unitor. -/
theorem smallEtaleInverseImage_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleInverseImageCompTo.{u, w} f (𝟙 Y) f (Category.comp_id f).symm =
      Functor.isoWhiskerRight (smallEtaleInverseImageIdIso.{u, w} Y)
          (smallEtaleInverseImage.{u, w} f) ≪≫
        Functor.leftUnitor (smallEtaleInverseImage.{u, w} f) := by
  exact Adjunction.leftAdjointCompIso_id_comp
    (smallEtaleInverseImageAdjunction.{u, w} (𝟙 Y))
    (smallEtaleInverseImageAdjunction.{u, w} f)
    (smallEtaleDirectImageCompTo.{u, w} f (𝟙 Y) f (Category.comp_id f).symm)
    (smallEtaleDirectImageIdIso.{u, w} Y) (smallEtaleDirectImage_comp_id.{u, w} f)

/-- Inverse image left scheme identity comparison is its unitor path.

The comparison for `𝟙 ≫ f` agrees with the whiskered identity inverse-image comparison and the
right functor unitor. -/
theorem smallEtaleInverseImage_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallEtaleInverseImageCompTo.{u, w} (𝟙 X) f f (Category.id_comp f).symm =
      Functor.isoWhiskerLeft (smallEtaleInverseImage.{u, w} f)
          (smallEtaleInverseImageIdIso.{u, w} X) ≪≫
        Functor.rightUnitor (smallEtaleInverseImage.{u, w} f) := by
  exact Adjunction.leftAdjointCompIso_comp_id
    (smallEtaleInverseImageAdjunction.{u, w} f)
    (smallEtaleInverseImageAdjunction.{u, w} (𝟙 X))
    (smallEtaleDirectImageCompTo.{u, w} (𝟙 X) f f (Category.id_comp f).symm)
    (smallEtaleDirectImageIdIso.{u, w} X) (smallEtaleDirectImage_id_comp.{u, w} f)

/-- Inverse image composition comparisons satisfy associativity.

The two comparison paths for three inverse-image functors, in reversed scheme order, agree
after the functor associator. -/
theorem smallEtaleInverseImage_assoc {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    Functor.isoWhiskerLeft (smallEtaleInverseImage.{u, w} h)
        (smallEtaleInverseImageCompTo.{u, w} f g (f ≫ g) rfl) ≪≫
        smallEtaleInverseImageCompTo.{u, w} (f ≫ g) h (f ≫ g ≫ h)
          (Category.assoc f g h).symm =
      (Functor.associator (smallEtaleInverseImage.{u, w} h)
          (smallEtaleInverseImage.{u, w} g) (smallEtaleInverseImage.{u, w} f)).symm ≪≫
        Functor.isoWhiskerRight (smallEtaleInverseImageCompTo.{u, w} g h (g ≫ h) rfl)
          (smallEtaleInverseImage.{u, w} f) ≪≫
        smallEtaleInverseImageCompTo.{u, w} f (g ≫ h) (f ≫ g ≫ h) rfl := by
  exact Adjunction.leftAdjointCompIso_assoc
    (smallEtaleInverseImageAdjunction.{u, w} h)
    (smallEtaleInverseImageAdjunction.{u, w} g)
    (smallEtaleInverseImageAdjunction.{u, w} f)
    (smallEtaleInverseImageAdjunction.{u, w} (g ≫ h))
    (smallEtaleInverseImageAdjunction.{u, w} (f ≫ g))
    (smallEtaleInverseImageAdjunction.{u, w} (f ≫ g ≫ h))
    (smallEtaleDirectImageCompTo.{u, w} g h (g ≫ h) rfl)
    (smallEtaleDirectImageCompTo.{u, w} f g (f ≫ g) rfl)
    (smallEtaleDirectImageCompTo.{u, w} (f ≫ g) h (f ≫ g ≫ h) (Category.assoc f g h).symm)
    (smallEtaleDirectImageCompTo.{u, w} f (g ≫ h) (f ≫ g ≫ h) rfl)
    (smallEtaleDirectImage_assoc.{u, w} f g h)

/-- Identity comparison is compatible with the adjunction unit.

The inverse direct-image identity component is the identity adjunction unit followed by direct
image of the forward inverse-image identity component. -/
theorem smallEtaleInverseImageIdIso_unit (X : Scheme.{u})
    (Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (smallEtaleDirectImageIdIso.{u, w} X).inv.app Q =
      (smallEtaleInverseImageUnit.{u, w} (𝟙 X)).app Q ≫
        (smallEtaleDirectImage.{u, max u w} (𝟙 X)).map
          ((smallEtaleInverseImageIdIso.{u, w} X).hom.app Q) := by
  simpa only [smallEtaleInverseImageIdIso_mate, smallEtaleInverseImageUnit,
    Adjunction.id_unit, Functor.id_obj, NatTrans.id_app, Category.id_comp] using
    (unit_conjugateEquiv
      (Adjunction.id (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}))
      (smallEtaleInverseImageAdjunction.{u, w} (𝟙 X))
      (smallEtaleInverseImageIdIso.{u, w} X).hom Q)

/-- Identity comparison is compatible with the adjunction counit.

Inverse image of the inverse direct-image identity component followed by the counit equals the
forward inverse-image identity component. -/
theorem smallEtaleInverseImageIdIso_counit (X : Scheme.{u})
    (R : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImage.{u, w} (𝟙 X)).map
        ((smallEtaleDirectImageIdIso.{u, w} X).inv.app R) ≫
        (smallEtaleInverseImageCounit.{u, w} (𝟙 X)).app R =
      (smallEtaleInverseImageIdIso.{u, w} X).hom.app R := by
  simpa only [smallEtaleInverseImageIdIso_mate, smallEtaleInverseImageCounit,
    Adjunction.id_counit, Functor.id_obj, Functor.comp_obj, NatTrans.id_app,
    Category.comp_id] using
    (conjugateEquiv_counit
      (Adjunction.id (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}))
      (smallEtaleInverseImageAdjunction.{u, w} (𝟙 X))
      (smallEtaleInverseImageIdIso.{u, w} X).hom R)

/-- Composition comparison is compatible with the adjunction unit.

The successive adjunction unit followed by the direct-image composition comparison equals the
composite unit followed by direct image of the inverse inverse-image comparison. -/
theorem smallEtaleInverseImageCompIso_unit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (Q : Sheaf Z.smallEtaleTopology AddCommGrpCat.{max u w}) :
    ((smallEtaleInverseImageAdjunction.{u, w} g).comp
        (smallEtaleInverseImageAdjunction.{u, w} f)).unit.app Q ≫
        (smallEtaleDirectImageCompIso.{u, w} f g).hom.app
          ((smallEtaleInverseImage.{u, w} g ⋙ smallEtaleInverseImage.{u, w} f).obj Q) =
      (smallEtaleInverseImageUnit.{u, w} (f ≫ g)).app Q ≫
        (smallEtaleDirectImage.{u, max u w} (f ≫ g)).map
          ((smallEtaleInverseImageCompIso.{u, w} f g).inv.app Q) := by
  simpa only [smallEtaleInverseImageCompIso_mate, smallEtaleInverseImageUnit] using
    (unit_conjugateEquiv
      ((smallEtaleInverseImageAdjunction.{u, w} g).comp
        (smallEtaleInverseImageAdjunction.{u, w} f))
      (smallEtaleInverseImageAdjunction.{u, w} (f ≫ g))
      (smallEtaleInverseImageCompIso.{u, w} f g).inv Q)

/-- Composition comparison is compatible with the adjunction counit.

Inverse image along the composite of the direct-image comparison followed by its counit equals
the inverse inverse-image comparison followed by the successive counit. -/
theorem smallEtaleInverseImageCompIso_counit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImage.{u, w} (f ≫ g)).map
        ((smallEtaleDirectImageCompIso.{u, w} f g).hom.app R) ≫
        (smallEtaleInverseImageCounit.{u, w} (f ≫ g)).app R =
      (smallEtaleInverseImageCompIso.{u, w} f g).inv.app
          ((smallEtaleDirectImage.{u, max u w} f ⋙ smallEtaleDirectImage.{u, max u w} g).obj R) ≫
        ((smallEtaleInverseImageAdjunction.{u, w} g).comp
          (smallEtaleInverseImageAdjunction.{u, w} f)).counit.app R := by
  simpa only [smallEtaleInverseImageCompIso_mate, smallEtaleInverseImageCounit] using
    (conjugateEquiv_counit
      ((smallEtaleInverseImageAdjunction.{u, w} g).comp
        (smallEtaleInverseImageAdjunction.{u, w} f))
      (smallEtaleInverseImageAdjunction.{u, w} (f ≫ g))
      (smallEtaleInverseImageCompIso.{u, w} f g).inv R)

/-- Identity comparison naturality and adjunction conditions.

These conditions state the identity isomorphisms for both sheaf images, their naturality, the
mate equality, and compatibility with the identity adjunction unit and counit. -/
def SmallEtaleIdentityCoherence (X : Scheme.{u}) : Prop :=
  let D := smallEtaleDirectImage.{u, max u w} (𝟙 X)
  let L := smallEtaleInverseImage.{u, w} (𝟙 X)
  let eD := smallEtaleDirectImageIdIso.{u, w} X
  let eL := smallEtaleInverseImageIdIso.{u, w} X
  Nonempty (D ≅ 𝟭 _) ∧ Nonempty (L ≅ 𝟭 _) ∧
  (∀ (Q Q' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (τ : Q ⟶ Q'),
    D.map τ ≫ eD.hom.app Q' = eD.hom.app Q ≫ τ) ∧
  (∀ (Q Q' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (τ : Q ⟶ Q'),
    L.map τ ≫ eL.hom.app Q' = eL.hom.app Q ≫ τ) ∧
  (conjugateEquiv (Adjunction.id (C := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}))
    (smallEtaleInverseImageAdjunction.{u, w} (𝟙 X)) eL.hom = eD.inv) ∧
  (∀ Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w},
    eD.inv.app Q = (smallEtaleInverseImageUnit.{u, w} (𝟙 X)).app Q ≫
      D.map (eL.hom.app Q)) ∧
  ∀ R : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w},
    L.map (eD.inv.app R) ≫ (smallEtaleInverseImageCounit.{u, w} (𝟙 X)).app R = eL.hom.app R

/-- Composition comparison naturality and adjunction conditions.

These conditions state both composition isomorphisms and their naturality, their adjunction-
mate relationship, unit and counit compatibility, and equality transport for every identified
composite. -/
def SmallEtalePairCoherence {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  let Df := smallEtaleDirectImage.{u, max u w} f
  let Dg := smallEtaleDirectImage.{u, max u w} g
  let Dfg := smallEtaleDirectImage.{u, max u w} (f ≫ g)
  let Lf := smallEtaleInverseImage.{u, w} f
  let Lg := smallEtaleInverseImage.{u, w} g
  let Lfg := smallEtaleInverseImage.{u, w} (f ≫ g)
  let eD := smallEtaleDirectImageCompIso.{u, w} f g
  let eL := smallEtaleInverseImageCompIso.{u, w} f g
  Nonempty (Df ⋙ Dg ≅ Dfg) ∧ Nonempty (Lg ⋙ Lf ≅ Lfg) ∧
  (∀ (Q Q' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) (τ : Q ⟶ Q'),
    (Df ⋙ Dg).map τ ≫ eD.hom.app Q' = eD.hom.app Q ≫ Dfg.map τ) ∧
  (∀ (Q Q' : Sheaf Z.smallEtaleTopology AddCommGrpCat.{max u w}) (τ : Q ⟶ Q'),
    (Lg ⋙ Lf).map τ ≫ eL.hom.app Q' = eL.hom.app Q ≫ Lfg.map τ) ∧
  (conjugateEquiv ((smallEtaleInverseImageAdjunction.{u, w} g).comp
    (smallEtaleInverseImageAdjunction.{u, w} f))
    (smallEtaleInverseImageAdjunction.{u, w} (f ≫ g)) eL.inv = eD.hom) ∧
  (∀ Q : Sheaf Z.smallEtaleTopology AddCommGrpCat.{max u w},
    ((smallEtaleInverseImageAdjunction.{u, w} g).comp
      (smallEtaleInverseImageAdjunction.{u, w} f)).unit.app Q ≫ eD.hom.app ((Lg ⋙ Lf).obj Q) =
      (smallEtaleInverseImageUnit.{u, w} (f ≫ g)).app Q ≫ Dfg.map (eL.inv.app Q)) ∧
  (∀ R : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w},
    Lfg.map (eD.hom.app R) ≫ (smallEtaleInverseImageCounit.{u, w} (f ≫ g)).app R =
      eL.inv.app ((Df ⋙ Dg).obj R) ≫
        ((smallEtaleInverseImageAdjunction.{u, w} g).comp
          (smallEtaleInverseImageAdjunction.{u, w} f)).counit.app R) ∧
  ∀ (fg : X ⟶ Z) (hfg : fg = f ≫ g),
    smallEtaleDirectImageCompTo.{u, w} f g fg hfg =
      eD ≪≫ smallEtaleDirectImageCongr.{u, w} hfg.symm ∧
    smallEtaleInverseImageCompTo.{u, w} f g fg hfg =
      eL ≪≫ smallEtaleInverseImageCongr.{u, w} hfg.symm

/-- Left and right identity coherence of both sheaf images.

The four conditions identify direct- and inverse-image composition with either scheme identity
with the corresponding whiskered identity comparisons and functor unitors. -/
def SmallEtaleUnitCoherence {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  (smallEtaleDirectImageCompTo.{u, w} f (𝟙 Y) f (Category.comp_id f).symm =
    Functor.isoWhiskerLeft (smallEtaleDirectImage.{u, max u w} f)
      (smallEtaleDirectImageIdIso.{u, w} Y) ≪≫
      Functor.rightUnitor (smallEtaleDirectImage.{u, max u w} f)) ∧
  (smallEtaleDirectImageCompTo.{u, w} (𝟙 X) f f (Category.id_comp f).symm =
    Functor.isoWhiskerRight (smallEtaleDirectImageIdIso.{u, w} X)
      (smallEtaleDirectImage.{u, max u w} f) ≪≫
      Functor.leftUnitor (smallEtaleDirectImage.{u, max u w} f)) ∧
  (smallEtaleInverseImageCompTo.{u, w} f (𝟙 Y) f (Category.comp_id f).symm =
    Functor.isoWhiskerRight (smallEtaleInverseImageIdIso.{u, w} Y)
      (smallEtaleInverseImage.{u, w} f) ≪≫
      Functor.leftUnitor (smallEtaleInverseImage.{u, w} f)) ∧
  (smallEtaleInverseImageCompTo.{u, w} (𝟙 X) f f (Category.id_comp f).symm =
    Functor.isoWhiskerLeft (smallEtaleInverseImage.{u, w} f)
      (smallEtaleInverseImageIdIso.{u, w} X) ≪≫
      Functor.rightUnitor (smallEtaleInverseImage.{u, w} f))

/-- Associativity conditions of direct and inverse image comparisons.

The two conditions equate the comparison paths for three direct images and for the reversed
three inverse images, including functor associators and scheme-composition equality. -/
def SmallEtaleAssociativityCoherence {X Y Z T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) : Prop :=
  (Functor.isoWhiskerLeft (smallEtaleDirectImage.{u, max u w} f)
      (smallEtaleDirectImageCompTo.{u, w} g h (g ≫ h) rfl) ≪≫
      smallEtaleDirectImageCompTo.{u, w} f (g ≫ h) (f ≫ g ≫ h) rfl =
    (Functor.associator (smallEtaleDirectImage.{u, max u w} f)
      (smallEtaleDirectImage.{u, max u w} g)
      (smallEtaleDirectImage.{u, max u w} h)).symm ≪≫
      Functor.isoWhiskerRight (smallEtaleDirectImageCompTo.{u, w} f g (f ≫ g) rfl)
        (smallEtaleDirectImage.{u, max u w} h) ≪≫
      smallEtaleDirectImageCompTo.{u, w} (f ≫ g) h (f ≫ g ≫ h)
        (Category.assoc f g h).symm) ∧
  (Functor.isoWhiskerLeft (smallEtaleInverseImage.{u, w} h)
      (smallEtaleInverseImageCompTo.{u, w} f g (f ≫ g) rfl) ≪≫
      smallEtaleInverseImageCompTo.{u, w} (f ≫ g) h (f ≫ g ≫ h)
        (Category.assoc f g h).symm =
    (Functor.associator (smallEtaleInverseImage.{u, w} h)
      (smallEtaleInverseImage.{u, w} g) (smallEtaleInverseImage.{u, w} f)).symm ≪≫
      Functor.isoWhiskerRight (smallEtaleInverseImageCompTo.{u, w} g h (g ≫ h) rfl)
        (smallEtaleInverseImage.{u, w} f) ≪≫
      smallEtaleInverseImageCompTo.{u, w} f (g ≫ h) (f ≫ g ≫ h) rfl)

/-- Small étale sheaf image comparisons satisfy all coherence conditions.

Identity, pairwise composition, left and right units, and triple associativity satisfy the
stated naturality and adjunction coherence conditions for every scheme and every composable
set of scheme maps. -/
theorem original_small_etale_sheaf_functor_coherence :
    (∀ X : Scheme.{u}, SmallEtaleIdentityCoherence.{u, w} X) ∧
    (∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), SmallEtalePairCoherence.{u, w} f g) ∧
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), SmallEtaleUnitCoherence.{u, w} f) ∧
    ∀ {X Y Z T : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
      SmallEtaleAssociativityCoherence.{u, w} f g h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    dsimp only [SmallEtaleIdentityCoherence]
    exact ⟨⟨smallEtaleDirectImageIdIso.{u, w} X⟩, ⟨smallEtaleInverseImageIdIso.{u, w} X⟩,
      (fun Q Q' τ => smallEtaleDirectImageIdIso_naturality.{u, w} X τ),
      (fun Q Q' τ => smallEtaleInverseImageIdIso_naturality.{u, w} X τ),
      smallEtaleInverseImageIdIso_mate.{u, w} X,
      (fun Q => smallEtaleInverseImageIdIso_unit.{u, w} X Q),
      (fun R => smallEtaleInverseImageIdIso_counit.{u, w} X R)⟩
  · intro X Y Z f g
    dsimp only [SmallEtalePairCoherence]
    exact ⟨⟨smallEtaleDirectImageCompIso.{u, w} f g⟩, ⟨smallEtaleInverseImageCompIso.{u, w} f g⟩,
      (fun Q Q' τ => smallEtaleDirectImageCompIso_naturality.{u, w} f g τ),
      (fun Q Q' τ => smallEtaleInverseImageCompIso_naturality.{u, w} f g τ),
      smallEtaleInverseImageCompIso_mate.{u, w} f g,
      (fun Q => smallEtaleInverseImageCompIso_unit.{u, w} f g Q),
      (fun R => smallEtaleInverseImageCompIso_counit.{u, w} f g R),
      (fun fg hfg => ⟨smallEtaleDirectImageCompTo_eq.{u, w} f g fg hfg,
        smallEtaleInverseImageCompTo_eq.{u, w} f g fg hfg⟩)⟩
  · intro X Y f
    exact ⟨smallEtaleDirectImage_comp_id.{u, w} f, smallEtaleDirectImage_id_comp.{u, w} f,
      smallEtaleInverseImage_comp_id.{u, w} f, smallEtaleInverseImage_id_comp.{u, w} f⟩
  · intro X Y Z T f g h
    exact ⟨smallEtaleDirectImage_assoc.{u, w} f g h, smallEtaleInverseImage_assoc.{u, w} f g h⟩

end AlgebraicGeometry.Scheme.DerivedSections
