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

public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude
public import Mathlib.Algebra.Homology.FullSubcategory
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Unbounded derived functors from actual functorial injective models

An actual functor `ρ` from integer cochain complexes to complexes of injective
objects, with a natural quasi-isomorphism `K → ρ(K)`, gives a native right
derivability structure. If an additive functor has finite ordinary upper
cohomological dimension, it preserves quasi-isomorphisms between these models.
Its unbounded right-derived functor therefore exists through the native
localization and Kan-extension APIs.

For any right-derived functor equipped with its genuine universal unit, the
unit on an injective model is proved invertible. It gives a natural comparison
with termwise application to `ρ(K)`, and the upper amplitude is `b+d` on every
derived object with cohomology at most `b`.

The resolution functor and its quasi-isomorphism are mathematical input data,
not a claimed replacement factory for every site. A functorial K-injective
replacement with injective terms supplies these data, but termwise injectivity
alone does not assert K-injectivity or unit computation. The computation below
uses the proved finite-dimension derivability argument.
-/

@[expose] public section
noncomputable section

open CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory C] [HasDerivedCategory D]

private abbrev injectiveLocalizer :
    LocalizerMorphism
      (MorphismProperty.inverseImage
        (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
        (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
  LocalizerMorphism.ofEq rfl

variable (F : C ⥤ D) [F.Additive] (d : ℕ)
  (hF : FunctorFamily.VanishesAbove F.rightDerived d)
  (ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ)
  (ι : 𝟭 (CochainComplex C ℤ) ⟶ ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ)))
  (hι : ∀ K : CochainComplex C ℤ, QuasiIso (ι.app K))

include ρ ι hι in
private lemma injectiveLocalizer_rightDerivability :
    (injectiveLocalizer (C := C)).IsRightDerivabilityStructure := by
  letI : (injectiveLocalizer (C := C)).functor.Full :=
    inferInstanceAs (Functor.Full
      (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)))
  letI : (injectiveLocalizer (C := C)).functor.Faithful :=
    inferInstanceAs (Functor.Faithful
      (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)))
  apply LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions
    (injectiveLocalizer (C := C)) ι
  · intro K
    exact hι K
  · rfl

include d hF in
private lemma injectiveLocalizer_derives :
    (injectiveLocalizer (C := C)).Derives (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) := by
  intro I J f hf
  change QuasiIso ((Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)).map f)
      at hf
  letI (n : ℤ) : Injective (((Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up
      ℤ)).obj I).X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (I.X n)))
  letI (n : ℤ) : Injective (((Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up
      ℤ)).obj J).X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (J.X n)))
  have hq := F.quasiIso_mapHomologicalComplex_of_injective d hF ((Functor.mapHomologicalComplex
      (InjectiveObject.ι C) (ComplexShape.up ℤ)).map f) hf
  change IsIso (DerivedCategory.Q.map
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((Functor.mapHomologicalComplex
        (InjectiveObject.ι C) (ComplexShape.up ℤ)).map f)))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso D _).2 hq

include d hF ρ ι hι in
/-- Actual functorial injective resolutions and finite ordinary cohomological
dimension construct the existence of a right-derived functor on the entire
unbounded derived category. -/
theorem hasRightDerivedFunctor_of_functorialInjectiveResolutions :
    (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  letI := injectiveLocalizer_rightDerivability ρ ι hι
  haveI := (injectiveLocalizer_derives F d hF).hasPointwiseRightDerivedFunctor
  infer_instance

section GivenRightDerived

variable (RF : DerivedCategory C ⥤ DerivedCategory D)
  (ε : (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⟶ DerivedCategory.Q
      ⋙ RF) [RF.IsRightDerivedFunctor ε (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]

include d hF ρ ι hι in
/-- The genuine derived unit is invertible on every injective model. Its
invertibility is derived from the replacement and finite-dimension data. -/
theorem isIso_unit_of_functorialInjectiveResolutions
    (J : CochainComplex (InjectiveObject C) ℤ) : IsIso (ε.app ((Functor.mapHomologicalComplex
        (InjectiveObject.ι C) (ComplexShape.up ℤ)).obj J)) := by
  letI := injectiveLocalizer_rightDerivability ρ ι hι
  exact (injectiveLocalizer_derives F d hF).isIso_of_isRightDerivedFunctor ε J

include d hF ρ ι hι in
/-- Suppose the ordinary right-derived functors of an additive `F` vanish
above `d`, and `ρ` replaces every integer complex by a termwise-injective
one through a natural quasi-isomorphism `ι`. For any `RF` with its genuine
universal unit `ε`, the component `ε.app I` is invertible on each integer
complex `I` of injectives, using its canonical lift to injective objects. -/
theorem isIso_unit_of_injective (I : CochainComplex C ℤ)
    [∀ n : ℤ, Injective (I.X n)] : IsIso (ε.app I) := by
  let J : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) I (fun n => inferInstance)
  exact isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε J

include d hF ρ ι hι ε in
/-- Given functorial injective replacement `ρ` with natural quasi-isomorphism
`ι`, and an additive `F` whose ordinary right-derived values vanish above
`d`, the genuine universal unit of `RF` gives a natural isomorphism
`RF(Q(K)) ≅ Q(F(ρ(K)))` on every integer cochain complex `K`. No lower
boundedness is required. -/
def rightDerivedFunctorialInjectiveModelIso :
    DerivedCategory.Q ⋙ RF ≅ (ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C)
        (ComplexShape.up ℤ))) ⋙ (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) := by
  haveI : ∀ K : CochainComplex C ℤ,
      IsIso ((whiskerRight ι DerivedCategory.Q).app K) := by
    intro K
    change IsIso (DerivedCategory.Q.map (ι.app K))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 (hι K)
  haveI : IsIso (whiskerRight ι DerivedCategory.Q) := NatIso.isIso_of_isIso_app _
  haveI : ∀ K : CochainComplex C ℤ,
      IsIso ((whiskerLeft (ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C)
        (ComplexShape.up ℤ))) ε).app K) := by
    intro K
    change IsIso (ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ)).obj (ρ.obj K)))
    exact isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
  haveI : IsIso (whiskerLeft (ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ))) ε) := NatIso.isIso_of_isIso_app _
  exact (Functor.leftUnitor (DerivedCategory.Q ⋙ RF)).symm ≪≫
    (Functor.associator (𝟭 (CochainComplex C ℤ)) DerivedCategory.Q RF).symm ≪≫
    asIso (whiskerRight (whiskerRight ι DerivedCategory.Q) RF) ≪≫
    Functor.associator (ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up
        ℤ))) DerivedCategory.Q RF ≪≫
    (asIso (whiskerLeft (ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up
        ℤ))) ε)).symm

include d hF ρ ι hι in
/-- The forward comparison uses the image of the actual resolution map and
the inverse of the earned model-unit component. -/
lemma rightDerivedFunctorialInjectiveModelIso_hom_app (K : CochainComplex C ℤ) :
    letI := isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
    (rightDerivedFunctorialInjectiveModelIso F d hF ρ ι hι RF ε).hom.app K =
      RF.map (DerivedCategory.Q.map (ι.app K)) ≫ CategoryTheory.inv (ε.app
          ((Functor.mapHomologicalComplex
          (InjectiveObject.ι C) (ComplexShape.up ℤ)).obj (ρ.obj K))) := by
  letI := isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
  dsimp only [rightDerivedFunctorialInjectiveModelIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.leftUnitor, Functor.associator,
    whiskerRight_app, whiskerLeft_app, asIso_hom, asIso_inv]
  simp only [Category.id_comp, Category.comp_id, NatIso.isIso_inv_app,
    whiskerLeft_app, Functor.comp_obj]

include d hF ρ ι hι in
/-- The map from termwise application to the derived model, followed by the
computed comparison, is the actual image of the resolution map. -/
lemma rightDerivedFunctorialInjectiveModelIso_unit_app (K : CochainComplex C ℤ) :
    ε.app K ≫ (rightDerivedFunctorialInjectiveModelIso F d hF ρ ι hι RF ε).hom.app K =
      (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map (ι.app K) := by
  letI := isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
  rw [rightDerivedFunctorialInjectiveModelIso_hom_app]
  have hnat :
      (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map (ι.app K) ≫
          ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C)
            (ComplexShape.up ℤ)).obj (ρ.obj K)) =
        ε.app K ≫ RF.map (DerivedCategory.Q.map (ι.app K)) :=
    ε.naturality (ι.app K)
  calc
    ε.app K ≫ RF.map (DerivedCategory.Q.map (ι.app K)) ≫
        CategoryTheory.inv (ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C)
            (ComplexShape.up ℤ)).obj
            (ρ.obj K))) =
      ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map (ι.app K) ≫
          ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)).obj
          (ρ.obj K))) ≫
        CategoryTheory.inv (ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C)
            (ComplexShape.up ℤ)).obj
            (ρ.obj K))) := by
          rw [← Category.assoc]
          exact congrArg (fun f => f ≫ CategoryTheory.inv
            (ε.app ((Functor.mapHomologicalComplex (InjectiveObject.ι C)
              (ComplexShape.up ℤ)).obj (ρ.obj K)))) hnat.symm
    _ = (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map (ι.app K) :=
        by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

include d hF ρ ι hι ε in
/-- Given functorial injective replacement `ρ` with natural quasi-isomorphism
`ι` on all integer complexes, and an additive `F` whose ordinary right-derived
values vanish above `d`, any `RF` with genuine universal unit `ε` sends a
derived object `X` with cohomology at most `b` to cohomology at most `b+d`.
The source object may be unbounded below. -/
theorem isLE_rightDerived_of_functorialInjectiveResolutions
    (X : DerivedCategory C) (b : ℤ) (hX : X.IsLE b) :
    (RF.obj X).IsLE (b + (d : ℤ)) := by
  letI := hX
  let K := DerivedCategory.Q.objPreimage X
  let eX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let I : CochainComplex C ℤ := (Functor.mapHomologicalComplex (InjectiveObject.ι C)
      (ComplexShape.up ℤ)).obj (ρ.obj K)
  letI (n : ℤ) : Injective (I.X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj ((ρ.obj K).X n)))
  haveI : (DerivedCategory.Q.obj K).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso eX.symm b
  haveI : IsIso (DerivedCategory.Q.map (ι.app K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 (hι K)
  let eι : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I :=
    asIso (DerivedCategory.Q.map (ι.app K))
  have hI : (DerivedCategory.Q.obj I).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso eι b
  have hmodel : (DerivedCategory.Q.obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).IsLE (b + (d : ℤ)) :=
    F.isLE_Q_mapHomologicalComplex_of_injective d hF I b hI
  letI := hmodel
  let eK : RF.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    (rightDerivedFunctorialInjectiveModelIso F d hF ρ ι hι RF ε).app K
  letI : (RF.obj (DerivedCategory.Q.obj K)).IsLE (b + (d : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_iso eK.symm (b + (d : ℤ))
  exact DerivedCategory.TStructure.t.isLE_of_iso (RF.mapIso eX) (b + (d : ℤ))

end GivenRightDerived

include d hF ρ ι hι in
/-- Given functorial injective replacement `ρ` with natural quasi-isomorphism
`ι` on all integer complexes, and an additive `F` whose ordinary right-derived
values vanish above `d`, the native total right-derived functor with its
universal unit, constructed from these data, sends each `X` with cohomology
at most `b` to cohomology at most `b+d`. No lower boundedness is required. -/
theorem isLE_totalRightDerived_of_functorialInjectiveResolutions
    (X : DerivedCategory C) (b : ℤ) (hX : X.IsLE b) :
    letI := hasRightDerivedFunctor_of_functorialInjectiveResolutions F d hF ρ ι hι
    (((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived
        DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))).obj X).IsLE (b + (d :
        ℤ)) := by
  letI := hasRightDerivedFunctor_of_functorialInjectiveResolutions F d hF ρ ι hι
  exact isLE_rightDerived_of_functorialInjectiveResolutions F d hF ρ ι hι
    ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived
        DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)))
        ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q (HomologicalComplex.quasiIso C
        (ComplexShape.up ℤ)))
    X b hX

end CategoryTheory.Functor
