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

local notation "B" => Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)
local notation "W" => HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

private def injectiveLocalizer : LocalizerMorphism (MorphismProperty.inverseImage W B) W :=
  LocalizerMorphism.ofEq rfl

variable (F : C ⥤ D) [F.Additive] (d : ℕ)
  (hF : FunctorFamily.VanishesAbove F.rightDerived d)
  (ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ)
  (ι : 𝟭 (CochainComplex C ℤ) ⟶ ρ ⋙ B)
  (hι : ∀ K : CochainComplex C ℤ, QuasiIso (ι.app K))

local notation "G" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

private lemma injectiveLocalizer_rightDerivability :
    (injectiveLocalizer (C := C)).IsRightDerivabilityStructure := by
  apply LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions
    (injectiveLocalizer (C := C)) ι
  · intro K
    exact hι K
  · rfl

private lemma injectiveLocalizer_derives :
    (injectiveLocalizer (C := C)).Derives G := by
  intro I J f hf
  change QuasiIso ((B).map f) at hf
  letI (n : ℤ) : Injective (((B).obj I).X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (I.X n)))
  letI (n : ℤ) : Injective (((B).obj J).X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj (J.X n)))
  have hq := F.quasiIso_mapHomologicalComplex_of_injective d hF ((B).map f) hf
  change IsIso (DerivedCategory.Q.map
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ((B).map f)))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).2 hq

/-- Actual functorial injective resolutions and finite ordinary cohomological
dimension construct the existence of a right-derived functor on the entire
unbounded derived category. -/
theorem hasRightDerivedFunctor_of_functorialInjectiveResolutions :
    (G).HasRightDerivedFunctor W := by
  letI := injectiveLocalizer_rightDerivability ρ ι hι
  haveI := (injectiveLocalizer_derives F d hF).hasPointwiseRightDerivedFunctor
  infer_instance

section GivenRightDerived

variable (RF : DerivedCategory C ⥤ DerivedCategory D)
  (ε : G ⟶ DerivedCategory.Q ⋙ RF) [RF.IsRightDerivedFunctor ε W]

/-- The genuine derived unit is invertible on every injective model. Its
invertibility is derived from the replacement and finite-dimension data. -/
theorem isIso_unit_of_functorialInjectiveResolutions
    (J : CochainComplex (InjectiveObject C) ℤ) : IsIso (ε.app ((B).obj J)) := by
  letI := injectiveLocalizer_rightDerivability ρ ι hι
  exact (injectiveLocalizer_derives F d hF).isIso_of_isRightDerivedFunctor ε J

/-- The computed unit is invertible on any actual termwise-injective
integer complex, using its canonical lift to injective objects. -/
theorem isIso_unit_of_injective (I : CochainComplex C ℤ)
    [∀ n : ℤ, Injective (I.X n)] : IsIso (ε.app I) := by
  let J : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty (isInjective C) I (fun n => inferInstance)
  exact isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε J

/-- The computed model comparison is a natural isomorphism on all integer
cochain complexes, without a lower boundedness assumption. -/
def rightDerivedFunctorialInjectiveModelIso :
    DerivedCategory.Q ⋙ RF ≅ (ρ ⋙ B) ⋙ G := by
  haveI : IsIso (whiskerRight ι DerivedCategory.Q) := by
    apply NatIso.isIso_of_isIso_app
    intro K
    change IsIso (DerivedCategory.Q.map (ι.app K))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _).2 (hι K)
  haveI : IsIso (whiskerLeft (ρ ⋙ B) ε) := by
    apply NatIso.isIso_of_isIso_app
    intro K
    exact isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
  exact (Functor.leftUnitor (DerivedCategory.Q ⋙ RF)).symm ≪≫
    (Functor.associator (𝟭 (CochainComplex C ℤ)) DerivedCategory.Q RF).symm ≪≫
    asIso (whiskerRight (whiskerRight ι DerivedCategory.Q) RF) ≪≫
    Functor.associator (ρ ⋙ B) DerivedCategory.Q RF ≪≫
    (asIso (whiskerLeft (ρ ⋙ B) ε)).symm

/-- The forward comparison uses the image of the actual resolution map and
the inverse of the earned model-unit component. -/
lemma rightDerivedFunctorialInjectiveModelIso_hom_app (K : CochainComplex C ℤ) :
    (rightDerivedFunctorialInjectiveModelIso F d hF ρ ι hι RF ε).hom.app K =
      RF.map (DerivedCategory.Q.map (ι.app K)) ≫ inv (ε.app ((B).obj (ρ.obj K))) := by
  dsimp only [rightDerivedFunctorialInjectiveModelIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.leftUnitor, Functor.associator,
    whiskerRight_app, whiskerLeft_app, asIso_hom, asIso_inv]
  simp only [Category.id_comp, Category.comp_id, NatTrans.inv_app]

/-- The map from termwise application to the derived model, followed by the
computed comparison, is the actual image of the resolution map. -/
lemma rightDerivedFunctorialInjectiveModelIso_unit_app (K : CochainComplex C ℤ) :
    ε.app K ≫ (rightDerivedFunctorialInjectiveModelIso F d hF ρ ι hι RF ε).hom.app K =
      (G).map (ι.app K) := by
  letI := isIso_unit_of_functorialInjectiveResolutions F d hF ρ ι hι RF ε (ρ.obj K)
  rw [rightDerivedFunctorialInjectiveModelIso_hom_app]
  calc
    ε.app K ≫ RF.map (DerivedCategory.Q.map (ι.app K)) ≫
        inv (ε.app ((B).obj (ρ.obj K))) =
      ((G).map (ι.app K) ≫ ε.app ((B).obj (ρ.obj K))) ≫
        inv (ε.app ((B).obj (ρ.obj K))) := by
          rw [← Category.assoc, ← ε.naturality (ι.app K)]
    _ = (G).map (ι.app K) := by
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- A right-derived functor with its genuine universal unit has finite upper
amplitude on unbounded complexes, using actual functorial injective models. -/
theorem isLE_rightDerived_of_functorialInjectiveResolutions
    (X : DerivedCategory C) (b : ℤ) (hX : X.IsLE b) :
    (RF.obj X).IsLE (b + (d : ℤ)) := by
  letI := hX
  let K := DerivedCategory.Q.objPreimage X
  let eX : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  let I : CochainComplex C ℤ := (B).obj (ρ.obj K)
  letI (n : ℤ) : Injective (I.X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι C).obj ((ρ.obj K).X n)))
  haveI : (DerivedCategory.Q.obj K).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso eX.symm b
  haveI : IsIso (DerivedCategory.Q.map (ι.app K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _).2 (hι K)
  have hI : (DerivedCategory.Q.obj I).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso (asIso (DerivedCategory.Q.map (ι.app K))) b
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

/-- The native total right-derived functor, whose existence is constructed
from the model data, satisfies the same unbounded upper-amplitude bound. -/
theorem isLE_totalRightDerived_of_functorialInjectiveResolutions
    (X : DerivedCategory C) (b : ℤ) (hX : X.IsLE b) :
    letI := hasRightDerivedFunctor_of_functorialInjectiveResolutions F d hF ρ ι hι
    (((G).totalRightDerived DerivedCategory.Q W).obj X).IsLE (b + (d : ℤ)) := by
  letI := hasRightDerivedFunctor_of_functorialInjectiveResolutions F d hF ρ ι hι
  exact isLE_rightDerived_of_functorialInjectiveResolutions F d hF ρ ι hι
    ((G).totalRightDerived DerivedCategory.Q W) ((G).totalRightDerivedUnit DerivedCategory.Q W)
    X b hX

end CategoryTheory.Functor
