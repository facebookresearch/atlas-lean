/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions `DerivedCategory.Minus.Q`, `DerivedCategory.Minus.QCompιIso`, and the
additive instance are adapted from Mathlib/Algebra/Homology/DerivedCategory/Plus.lean.

Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.MinusOppositeEquivalence
public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinusDual

/-!
# Left derived functors on bounded-above derived categories

Let `C,D` be abelian, with independently chosen derived categories for both categories
and their opposites. The native category `CochainComplex.Minus C` localizes at its
quasi-isomorphisms to `DerivedCategory.Minus C` through `DerivedCategory.Minus.Q`.

For additive `F : C ⥤ D` and enough projectives in `C`, opposite right derivation gives
`F.leftDerivedFunctorMinus : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D`.
Its counit is `Q C ⋙ F.leftDerivedFunctorMinus ⟶ F.mapCochainComplexMinus ⋙ Q D`.
For a bounded-above complex with projective terms, the counit computes the derived
value by the termwise mapped complex, with no exactness assumption on `F`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC uD vD wC wCo wD wDo

namespace DerivedCategory.Minus

variable (C : Type uC) [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- For abelian `C` with a chosen derived category, localization of native bounded-above
cochain complexes into `DerivedCategory.Minus C`. -/
@[implicit_reducible]
def Q : CochainComplex.Minus C ⥤ DerivedCategory.Minus C :=
  ObjectProperty.lift _ (CochainComplex.Minus.ι C ⋙ DerivedCategory.Q)
    (fun ⟨K, n, hn⟩ => ⟨n, by dsimp; infer_instance⟩)

/-- For abelian `C` with a chosen derived category, bounded-above localization agrees
with localization of the underlying cochain complex. -/
def QCompιIso : Q C ⋙ DerivedCategory.Minus.ι ≅
    CochainComplex.Minus.ι C ⋙ DerivedCategory.Q :=
  ObjectProperty.liftCompιIso ..

instance : (Q C).Additive :=
  have := Functor.additive_of_iso (QCompιIso C).symm
  Functor.additive_of_comp_faithful _ DerivedCategory.Minus.ι

variable [HasDerivedCategory.{wCo} Cᵒᵖ]

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, bounded-above localization
commutes with the opposite bounded-below equivalences. -/
def QCompMinusOppositeEquivalenceIso :
    Q C ⋙ (DerivedCategory.minusOppositeEquivalence C).functor ≅
      (CochainComplex.minusOppositePlusEquivalence C).functor ⋙ BoundedAboveDual.Q C :=
  NatIso.ofComponents
    (fun K =>
      let P := unop ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)
      let e := (DerivedCategory.Opposite.forwardFac C).app (op K.obj) ≪≫
        ((DerivedCategory.Plus.QCompιIso Cᵒᵖ).app P).symm
      (ObjectProperty.isoMk (DerivedCategory.TStructure.t (C := Cᵒᵖ)).plus e).op.symm)
    (by
      intro K L f
      apply Quiver.Hom.unop_inj
      apply ObjectProperty.hom_ext
      let PK := unop ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)
      let PL := unop ((CochainComplex.minusOppositePlusEquivalence C).functor.obj L)
      let g := ((CochainComplex.minusOppositePlusEquivalence C).functor.map f).unop
      have hRaw := (DerivedCategory.Opposite.forwardFac C).inv.naturality f.hom.op
      have hPlus := (DerivedCategory.Plus.QCompιIso Cᵒᵖ).hom.naturality g
      change (DerivedCategory.Plus.QCompιIso Cᵒᵖ).hom.app PL ≫
          (DerivedCategory.Opposite.forwardFac C).inv.app (op L.obj) ≫
          (DerivedCategory.Opposite.forward C).map (DerivedCategory.Q.map f.hom).op =
        (DerivedCategory.Plus.Q.map g).hom ≫
          ((DerivedCategory.Plus.QCompιIso Cᵒᵖ).hom.app PK ≫
            (DerivedCategory.Opposite.forwardFac C).inv.app (op K.obj))
      change DerivedCategory.Q.map ((CochainComplex.opEquivalence C).functor.map f.hom.op) ≫
          (DerivedCategory.Opposite.forwardFac C).inv.app (op K.obj) =
        (DerivedCategory.Opposite.forwardFac C).inv.app (op L.obj) ≫
          (DerivedCategory.Opposite.forward C).map (DerivedCategory.Q.map f.hom).op at hRaw
      change (DerivedCategory.Plus.Q.map g).hom ≫
          (DerivedCategory.Plus.QCompιIso Cᵒᵖ).hom.app PK =
        (DerivedCategory.Plus.QCompιIso Cᵒᵖ).hom.app PL ≫
          DerivedCategory.Q.map ((CochainComplex.opEquivalence C).functor.map f.hom.op) at hPlus
      rw [Category.assoc, ← hRaw, ← Category.assoc, ← hPlus, Category.assoc])

instance localization : (Q C).IsLocalization (CochainComplex.Minus.quasiIso C) := by
  let Ec := CochainComplex.minusOppositePlusEquivalence C
  let Ed := DerivedCategory.minusOppositeEquivalence C
  let L := BoundedAboveDual.Q C ⋙ Ed.inverse
  let _ : L.IsLocalization (CochainComplex.Plus.quasiIso Cᵒᵖ).op :=
    Functor.IsLocalization.of_equivalence_target (BoundedAboveDual.Q C)
      (CochainComplex.Plus.quasiIso Cᵒᵖ).op L Ed.symm (Iso.refl _)
  let e : Ec.inverse ⋙ Q C ≅ L :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (Ec.inverse ⋙ Q C) Ed.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) Ed.inverse ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft Ec.inverse (QCompMinusOppositeEquivalenceIso C)) Ed.inverse ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm Ed.inverse ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight Ec.counitIso (BoundedAboveDual.Q C))
        Ed.inverse ≪≫
      Functor.isoWhiskerRight (Functor.leftUnitor _) Ed.inverse
  refine Functor.IsLocalization.of_equivalence_source L
    (CochainComplex.Plus.quasiIso Cᵒᵖ).op (Q C) (CochainComplex.Minus.quasiIso C)
    Ec.symm ?_ ?_ e
  · intro K L f hf
    exact MorphismProperty.le_isoClosure _ _
      (CochainComplex.quasiIso_minusOppositePlusEquivalence_inverse_map C f hf)
  · intro K L f hf
    let _ : QuasiIso f.hom := hf
    apply isIso_of_fully_faithful DerivedCategory.Minus.ι
    change IsIso (DerivedCategory.Q.map f.hom)
    infer_instance

end DerivedCategory.Minus

namespace DerivedCategory.LeftDerivedMinus

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ]
  [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wDo} Dᵒᵖ]
  (F : C ⥤ D) [F.Additive]

/-- For additive `F : C ⥤ D` between abelian categories and a chosen derived category of `D`,
termwise application to native bounded-above complexes followed by localization. -/
def underived : CochainComplex.Minus C ⥤ DerivedCategory.Minus D :=
  F.mapCochainComplexMinus ⋙ DerivedCategory.Minus.Q D

private def mapReflectionIso :
    (CochainComplex.minusOppositePlusEquivalence C).functor ⋙ BoundedAboveDual.mapComplex F ≅
      F.mapCochainComplexMinus ⋙ (CochainComplex.minusOppositePlusEquivalence D).functor :=
  Iso.refl _

private def targetComparisonIso :
    ((CochainComplex.minusOppositePlusEquivalence D).functor ⋙ BoundedAboveDual.Q D) ⋙
        (DerivedCategory.minusOppositeEquivalence D).inverse ≅ DerivedCategory.Minus.Q D :=
  Functor.isoWhiskerRight (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso D).symm
      (DerivedCategory.minusOppositeEquivalence D).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Minus.Q D)
      (DerivedCategory.minusOppositeEquivalence D).unitIso.symm ≪≫ Functor.rightUnitor _

variable [EnoughProjectives C]

private def postDerived : (DerivedCategory.Plus Cᵒᵖ)ᵒᵖ ⥤ DerivedCategory.Minus D :=
  BoundedAboveDual.leftDerived F ⋙ (DerivedCategory.minusOppositeEquivalence D).inverse

private def postUnderived : (CochainComplex.Plus Cᵒᵖ)ᵒᵖ ⥤ DerivedCategory.Minus D :=
  (BoundedAboveDual.mapComplex F ⋙ BoundedAboveDual.Q D) ⋙
    (DerivedCategory.minusOppositeEquivalence D).inverse

private def postCounit : BoundedAboveDual.Q C ⋙ postDerived F ⟶ postUnderived F :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (BoundedAboveDual.counit F)
      (DerivedCategory.minusOppositeEquivalence D).inverse

private def underivedComparisonIso :
    (CochainComplex.minusOppositePlusEquivalence C).functor ⋙ postUnderived F ≅ underived F :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _).symm
      (DerivedCategory.minusOppositeEquivalence D).inverse ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight (mapReflectionIso F) (BoundedAboveDual.Q D))
      (DerivedCategory.minusOppositeEquivalence D).inverse ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _)
      (DerivedCategory.minusOppositeEquivalence D).inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F.mapCochainComplexMinus (targetComparisonIso (D := D))

end DerivedCategory.LeftDerivedMinus

namespace CategoryTheory.Functor

open DerivedCategory.LeftDerivedMinus

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wCo} Cᵒᵖ]
  [HasDerivedCategory.{wD} D] [HasDerivedCategory.{wDo} Dᵒᵖ]
  [EnoughProjectives C] (F : C ⥤ D) [F.Additive]

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, left derivation
`D⁻(C) ⥤ D⁻(D)` obtained by opposite right derivation. -/
@[no_expose]
def leftDerivedFunctorMinus : DerivedCategory.Minus C ⥤ DerivedCategory.Minus D :=
  (DerivedCategory.minusOppositeEquivalence C).functor ⋙ postDerived F

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, the counit
`Q C ⋙ LF ⟶ F.mapCochainComplexMinus ⋙ Q D` of bounded-above left derivation. -/
@[no_expose]
def leftDerivedFunctorMinusCounit :
    DerivedCategory.Minus.Q C ⋙ F.leftDerivedFunctorMinus ⟶ underived F :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).hom
      (postDerived F) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (CochainComplex.minusOppositePlusEquivalence C).functor (postCounit F) ≫
    (underivedComparisonIso F).hom

instance leftDerivedFunctorMinus_isLeftDerived :
    F.leftDerivedFunctorMinus.IsLeftDerivedFunctor F.leftDerivedFunctorMinusCounit
      (CochainComplex.Minus.quasiIso C) := by
  let _ : (DerivedCategory.minusOppositeEquivalence D).inverse.IsRightAdjoint :=
    (DerivedCategory.minusOppositeEquivalence D).isRightAdjoint_inverse
  have hPost : (postDerived F).IsLeftDerivedFunctor (postCounit F)
      (CochainComplex.Plus.quasiIso Cᵒᵖ).op := by
    dsimp only [postDerived, postCounit, postUnderived]
    infer_instance
  let Φ : LocalizerMorphism (CochainComplex.Minus.quasiIso C)
      (CochainComplex.Plus.quasiIso Cᵒᵖ).op :=
    { functor := (CochainComplex.minusOppositePlusEquivalence C).functor
      map := fun _ _ f hf =>
        (CochainComplex.minusOppositePlusEquivalence_map_quasiIso_iff C f).2 hf }
  let _ : Φ.functor.IsEquivalence :=
    (CochainComplex.minusOppositePlusEquivalence C).isEquivalence_functor
  let _ : (Φ.functor ⋙ DerivedCategory.BoundedAboveDual.Q C).IsLocalization
      (CochainComplex.Minus.quasiIso C) :=
    Functor.IsLocalization.of_equivalence_target (DerivedCategory.Minus.Q C)
      (CochainComplex.Minus.quasiIso C) _ (DerivedCategory.minusOppositeEquivalence C)
      (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).symm
  let _ : Φ.IsLocalizedEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization Φ
      (DerivedCategory.BoundedAboveDual.Q C)
  exact (LocalizerMorphism.isLeftDerivedFunctor_iff_precomp Φ
    (DerivedCategory.Minus.Q C) (DerivedCategory.BoundedAboveDual.Q C)
    (DerivedCategory.minusOppositeEquivalence C).functor
    (DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).symm
    F.leftDerivedFunctorMinusCounit (postCounit F)
    (underivedComparisonIso F) (Iso.refl _) (by
      dsimp only [leftDerivedFunctorMinusCounit]
      cat_disch)).1 hPost

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, the counit
is invertible on a native bounded-above complex `K` whose every term is projective. -/
theorem leftDerivedFunctorMinusCounit_isIso_of_projective (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    IsIso (F.leftDerivedFunctorMinusCounit.app K) := by
  let _ : IsIso ((DerivedCategory.BoundedAboveDual.counit F).app
      ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K)) :=
    DerivedCategory.BoundedAboveDual.counit_isIso_of_projective F K
  change IsIso (𝟙 _ ≫
    (postDerived F).map ((DerivedCategory.Minus.QCompMinusOppositeEquivalenceIso C).hom.app K) ≫
    𝟙 _ ≫ (𝟙 _ ≫ (DerivedCategory.minusOppositeEquivalence D).inverse.map
      ((DerivedCategory.BoundedAboveDual.counit F).app
        ((CochainComplex.minusOppositePlusEquivalence C).functor.obj K))) ≫
    (underivedComparisonIso F).hom.app K)
  infer_instance

/-- For additive `F : C ⥤ D` between abelian categories with enough projectives in `C`,
and chosen derived categories of both categories and their opposites, a bounded-above
complex `K` of projective terms has the computation isomorphism `LF(Q_C K) ≅ Q_D(FK)`. -/
def leftDerivedFunctorMinusObjIso (K : CochainComplex.Minus C)
    [∀ n : ℤ, Projective (K.obj.X n)] :
    F.leftDerivedFunctorMinus.obj ((DerivedCategory.Minus.Q C).obj K) ≅
      (DerivedCategory.Minus.Q D).obj (F.mapCochainComplexMinus.obj K) := by
  let _ : IsIso (F.leftDerivedFunctorMinusCounit.app K) :=
    F.leftDerivedFunctorMinusCounit_isIso_of_projective K
  exact asIso (F.leftDerivedFunctorMinusCounit.app K)

end CategoryTheory.Functor

end
