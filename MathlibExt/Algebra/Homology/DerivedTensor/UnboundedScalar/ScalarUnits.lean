/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.ScalarComposition
public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.AdditiveModelMaps

/-!
# Earned units for arbitrary-unbounded derived scalar models

An actual source K-projective/QI augmentation gives the identity-coefficient computation
isomorphism. Its naturality is proved in the source homotopy category, so localization
identifies the full-derived identity coefficient functor with the identity derived functor.

Native identity scalar extension then gives the scalar unit comparison. Coefficient
isomorphisms are transported through the existing homotopy and localization APIs; no
unit comparison or coherence law is input data. The actual source family is still an
explicit existence prerequisite, not an unconditional unbounded replacement factory.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  {F G : ModuleCat.{u} R ⥤ D} [F.Additive] [G.Additive]

/-- An actual coefficient isomorphism acts on all source models through native homotopy functors. -/
def sourceModelCoefficientIso (P : SourceModelFamily (R := R)) (e : F ≅ G) :
    sourceModelValue F P ≅ sourceModelValue G P :=
  Functor.isoWhiskerLeft (sourceReplacementFunctor P)
    (Functor.isoWhiskerRight (e.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh)

/-- Native localization transports actual coefficient isomorphisms to the full-derived model functors. -/
def sourceDerivedCoefficientIso (P : SourceModelFamily (R := R)) (e : F ≅ G) :
    sourceDerivedFunctor F P ≅ sourceDerivedFunctor G P :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (sourceModelValue F P) (sourceModelValue G P) _ _ (sourceModelCoefficientIso P e)

/-- Source QI augmentations earn the identity coefficient-model isomorphism. -/
def sourceModelIdentityAugmentationIso (P : SourceModelFamily (R := R)) :
    sourceModelValue (𝟭 (ModuleCat.{u} R)) P ≅ DerivedCategory.Q := by
  have h (X : CochainComplex (ModuleCat.{u} R) ℤ) :
      IsIso ((sourceModelOrdinaryAugmentation (𝟭 (ModuleCat.{u} R)) P).app X) := by
    change IsIso ((modelHomotopyValue (𝟭 (ModuleCat.{u} R))).map
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map (P X).augmentation) ≫
        (modelHomotopyValueIso (𝟭 (ModuleCat.{u} R))).hom.app X)
    rw [(modelHomotopyValueIso (𝟭 (ModuleCat.{u} R))).hom.naturality (P X).augmentation]
    change IsIso ((modelHomotopyValueObjIso (𝟭 (ModuleCat.{u} R)) (P X).complex).hom ≫
      DerivedCategory.Q.map (P X).augmentation)
    infer_instance
  letI : ∀ X, IsIso ((sourceModelOrdinaryAugmentation (𝟭 (ModuleCat.{u} R)) P).app X) := h
  exact asIso (sourceModelOrdinaryAugmentation (𝟭 (ModuleCat.{u} R)) P)

/-- Full-derived identity coefficients are the actual identity derived functor, from source augmentations. -/
def sourceDerivedIdentityIso (P : SourceModelFamily (R := R)) :
    sourceDerivedFunctor (𝟭 (ModuleCat.{u} R)) P ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (sourceModelValue (𝟭 (ModuleCat.{u} R)) P) DerivedCategory.Q _ _
    (sourceModelIdentityAugmentationIso P)

/-- Native identity scalar extension has its earned unit on the full derived category of arbitrary inputs. -/
def unboundedDerivedScalarIdentityIso (P : SourceModelFamily (R := R)) :
    unboundedDerivedScalarExtension (RingHom.id R) P ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) := by
  letI := BaseChange.extendModules_additive.{u, u, 0} (RingHom.id R)
  exact sourceDerivedCoefficientIso P (ModuleCat.extendScalarsId R) ≪≫ sourceDerivedIdentityIso P

end ModuleCat.DerivedTensor.UnboundedScalar
