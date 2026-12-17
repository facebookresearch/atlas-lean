/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleTwoLocalCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactTargetPostcomposition

/-!
# Underlying groups of two-local derived global sections

The module-valued total right derived global-sections functor, followed by
derived coefficient forgetting, identifies with additive-group-valued derived
sections after the underlying-sheaf change of coefficients. This uses the exact
target comparison and the ordinary global-sections comparison. The module,
module-sheaf, group-sheaf and group derived categories have independent worlds.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u wModule wS wAb wOut

namespace AlgebraicGeometry.Scheme.TwoLocalCoefficient

private instance targetForget_preservesFiniteLimits :
    PreservesFiniteLimits (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}) := by
  letI : (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}).IsRightAdjoint :=
    coefficientAdjunction.isRightAdjoint
  infer_instance

private instance targetForget_preservesFiniteColimits :
    PreservesFiniteColimits (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}) := by
  letI : (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).IsLeftAdjoint :=
    (show forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat ⊣
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
          ModuleCat.coextendScalars (algebraMap ℤ TwoLocal) from
      (ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ TwoLocal)).comp
        (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.toAdjunction).isLeftAdjoint
  infer_instance

/-- Coefficient forgetting is right adjoint to extension from integer modules. -/
private theorem coefficientForget_rightAdjointWitness :
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}).IsRightAdjoint :=
  coefficientAdjunction.isRightAdjoint

attribute [local instance] coefficientForget_rightAdjointWitness

/-- Coextension of scalars supplies the right adjoint to coefficient forgetting. -/
private theorem coefficientForget_leftAdjointWitness :
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}).IsLeftAdjoint :=
  (show forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat ⊣
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.coextendScalars (algebraMap ℤ TwoLocal) from
    (ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ TwoLocal)).comp
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.toAdjunction).isLeftAdjoint

attribute [local instance] coefficientForget_leftAdjointWitness

/-- The right-adjoint coefficient functor carries sheaves to sheaves. -/
private theorem coefficientSheaf_hasComposeWitness (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u}) := by
  infer_instance

attribute [local instance] coefficientSheaf_hasComposeWitness

/-- Coefficient forgetting on sheaves is additive in each component. -/
private theorem coefficientSheaf_additiveWitness (X : Scheme.{u}) :
    (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u})).Additive := by
  refine ⟨?_⟩
  intro A B f g
  apply (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat).map_injective
  ext T
  exact (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).map_add
    (f.hom.app T) (g.hom.app T)

attribute [local instance] coefficientSheaf_additiveWitness

/-- Coefficient forgetting on sheaves preserves finite colimits via its
coefficient left adjoint and the sheafification counit comparison. -/
private theorem coefficientSheaf_finiteColimitsWitness (X : Scheme.{u}) :
    PreservesFiniteColimits (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat.{u})) :=
  Sheaf.sheafCompose_preservesFiniteColimits_of_isLeftAdjoint _ _

attribute [local instance] coefficientSheaf_finiteColimitsWitness

/-- Additive-group-valued global sections are additive by the constant-sheaf adjunction. -/
private theorem groupGamma_additiveWitness (X : Scheme.{u}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).right_adjoint_additive

attribute [local instance] groupGamma_additiveWitness

/-- Module-valued global sections are additive by the constant-sheaf adjunction. -/
private theorem moduleGamma_additiveWitness (X : Scheme.{u}) :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).right_adjoint_additive

attribute [local instance] moduleGamma_additiveWitness

variable (X : Scheme.{u})
  [HasDerivedCategory.{wModule} (ModuleCat.{u} TwoLocal)]
  [HasDerivedCategory.{wS} (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal))]
  [HasDerivedCategory.{wAb} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasDerivedCategory.{wOut} AddCommGrpCat.{u}]

/-- Forgetting after module-valued total derived global sections is canonically
isomorphic to total derived sections after forgetting the sheaf coefficients. -/
def moduleDerivedSections_postcomposition_iso :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).rightDerivedFunctorCochain ⋙
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).mapDerivedCategory ≅
      (sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).mapDerivedCategory ⋙
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochain :=
  (rightDerivedCochainPostcompositionIso
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal))
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).symm ≪≫
      moduleDerivedSections_forget_iso X

/-- The module-valued cochain unit, transported through coefficient forgetting,
agrees with the original source-change unit and the ordinary sections comparison. -/
theorem moduleDerivedSections_postcomposition_iso_unit_app
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal)) ℤ) :
    (DerivedCategory.Q.map ((mapHomologicalComplexCompIso (Iso.refl
        (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
          forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) (.up ℤ)).inv.app K) ≫
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).mapDerivedCategoryFactors.inv.app
        (((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).mapHomologicalComplex
          (.up ℤ)).obj K) ≫
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).mapDerivedCategory.map
        ((Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).rightDerivedFunctorCochainUnit
          .app K)) ≫
        (moduleDerivedSections_postcomposition_iso X).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (((globalSections_forget_iso X).hom.mapHomologicalComplex
        (.up ℤ)).app K) ≫
          (rightDerivedCochainPrecompositionUnit
            (sheafCompose X.smallEtaleTopology
              (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat))
            (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u})).app K := by
  change _ ≫ ((rightDerivedCochainPostcompositionIso
      (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal))
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).inv.app (DerivedCategory.Q.obj K) ≫
        (moduleDerivedSections_forget_iso X).hom.app (DerivedCategory.Q.obj K)) = _
  rw [← Category.assoc, rightDerivedCochainPostcompositionIso_unit_inv_app]
  exact moduleDerivedSections_forget_iso_unit_app X K

end AlgebraicGeometry.Scheme.TwoLocalCoefficient
