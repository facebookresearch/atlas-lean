/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.LocalizationExactAdjunction
public import MathlibExt.CategoryTheory.Sites.SheafCoefficientAdjunction
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactRightAdjointPrecomposition
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Data.Nat.Prime.Int

/-!
# Two-local coefficients and actual unbounded derived sections

The coefficient ring is the discrete localization of the integers at `(2)`.
The native extension/restriction adjunction and localization flatness make
coefficient forgetting preserve K-injective complexes. The integer-module/
additive-group equivalence identifies this functor with actual underlying
additive-group forgetting, including the lifted coefficient object used in
the weight-two application.

The same native adjunction lifts to sheaves. On the full small étale site,
native affine-basis equivalence earns Grothendieck structure; no smallness of
the full étale category is assumed. Both the scheme and coefficient carrier
worlds are `u`, while all derived-category worlds remain independent.

The resulting unbounded comparison preserves the original cochain unit.
It applies before any cohomological-dimension bound, and neither proves a
uniform field bound nor supplies the external weight-two complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

universe u wS wAb wOut

namespace AlgebraicGeometry.Scheme.TwoLocalCoefficient

/-- The prime ideal `(2)` in the integers. -/
abbrev twoIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

instance twoIdeal_isPrime : twoIdeal.IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

/-- Discrete two-local integers, using the native localization at `(2)`. -/
abbrev TwoLocal := Localization.AtPrime twoIdeal

/-- The native extension/restriction adjunction, transported through the
actual integer-module/additive-group equivalence. Its right functor is the
literal underlying-additive-group forgetful functor. -/
def coefficientAdjunction :
    (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.extendScalars (algebraMap ℤ TwoLocal) ⊣
      forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ TwoLocal))

private instance coefficient_forget_isRightAdjoint :
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).IsRightAdjoint :=
  coefficientAdjunction.isRightAdjoint

private instance coefficient_forget_isLeftAdjoint :
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).IsLeftAdjoint :=
  (show forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat ⊣
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.coextendScalars (algebraMap ℤ TwoLocal) from
    (ModuleCat.restrictCoextendScalarsAdj (algebraMap ℤ TwoLocal)).comp
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.toAdjunction).isLeftAdjoint

private instance coefficient_left_additive :
    ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
      ModuleCat.extendScalars (algebraMap ℤ TwoLocal)).Additive :=
  coefficientAdjunction.left_adjoint_additive

private instance coefficient_left_preservesFiniteLimits :
    PreservesFiniteLimits
      ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.extendScalars (algebraMap ℤ TwoLocal)) := by
  letI : PreservesFiniteLimits
      (ModuleCat.extendScalars.{0, 0, u} (algebraMap ℤ TwoLocal)) :=
    ModuleCat.localization_extendScalars_preservesFiniteLimits
      (S := TwoLocal) twoIdeal.primeCompl
  infer_instance

/-- The lifted two-local integer coefficient has exactly the original
underlying additive-group carrier; no tensor or derived comparison is involved. -/
theorem lifted_coefficient_forget :
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).obj
        (ModuleCat.of TwoLocal (ULift.{u} TwoLocal)) =
      AddCommGrpCat.of (ULift.{u} TwoLocal) := rfl

/-- Actual underlying coefficient forgetting preserves unbounded K-injective
complexes; the native localization left adjoint is exact. -/
theorem coefficient_forget_isKInjective
    (I : CochainComplex (ModuleCat.{u} TwoLocal) ℤ) [I.IsKInjective] :
    (((forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).mapHomologicalComplex
      (.up ℤ)).obj I).IsKInjective :=
  coefficientAdjunction.isKInjective_mapCochainComplex I

variable (X : Scheme.{u})

private instance coefficient_sheaf_additive :
    (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).Additive where
  map_add {A B} f g := by
    apply (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat).map_injective
    ext T
    exact (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).map_add
      (f.hom.app T) (g.hom.app T)

private instance coefficient_sheaf_preservesFiniteLimits :
    PreservesFiniteLimits (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) := by
  infer_instance

private instance coefficient_sheaf_preservesFiniteColimits :
    PreservesFiniteColimits (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) :=
  Sheaf.sheafCompose_preservesFiniteColimits_of_isLeftAdjoint _ _

private instance coefficient_sheaf_left_preservesFiniteLimits :
    PreservesFiniteLimits (Sheaf.composeAndSheafify X.smallEtaleTopology
      ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.extendScalars (algebraMap ℤ TwoLocal))) :=
  Sheaf.composeAndSheafify_preservesFiniteLimits _ _

private instance coefficient_sheaf_left_additive :
    (Sheaf.composeAndSheafify X.smallEtaleTopology
      ((forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).asEquivalence.inverse ⋙
        ModuleCat.extendScalars (algebraMap ℤ TwoLocal))).Additive :=
  (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction).left_adjoint_additive

/-- The full small étale sheaf coefficient forgetful functor preserves
K-injective integer cochain complexes, through the native sheaf adjunction. -/
theorem sheaf_coefficient_forget_isKInjective
    (I : CochainComplex
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal)) ℤ) [I.IsKInjective] :
    (((sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).mapHomologicalComplex
      (.up ℤ)).obj I).IsKInjective :=
  (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction).isKInjective_mapCochainComplex I

private instance globalSections_additive :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u}).right_adjoint_additive

private instance moduleGlobalSections_additive :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} TwoLocal)).right_adjoint_additive

/-- Forgetting coefficients in the actual native module-valued global
sections agrees canonically with global sections of the underlying sheaf.
Both sides are compared with sections at the actual terminal étale object. -/
def globalSections_forget_iso :
    Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
        forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat ≅
      sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat) ⋙
          Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u} :=
  isoWhiskerRight
      (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology
        (ModuleCat.{u} TwoLocal) (terminalIsTerminal (C := X.Etale)))
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat) ≪≫
    (isoWhiskerLeft
      (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat))
      (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{u}
        (terminalIsTerminal (C := X.Etale)))).symm

variable
  [HasDerivedCategory.{wS} (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal))]
  [HasDerivedCategory.{wAb} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasDerivedCategory.{wOut} AddCommGrpCat.{u}]

/-- Native localization exactness and the native sheaf adjunction give the
actual unbounded source-change comparison for underlying derived sections. -/
def derivedSections_forget_iso :
    ((sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) ⋙
        Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochain ≅
      (sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).mapDerivedCategory ⋙
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochain :=
  Functor.rightDerivedCochainPrecompositionIso _ _
    (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction)

/-- The right derived functor of the ordinary composite of module-valued global
sections with coefficient forgetting is canonically isomorphic to derived
coefficient change on sheaves followed by additive-group-valued derived sections. -/
def moduleDerivedSections_forget_iso :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
      forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).rightDerivedFunctorCochain ≅
      (sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).mapDerivedCategory ⋙
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochain :=
  rightDerivedNatIso _ _
      (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
        forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).rightDerivedFunctorCochainUnit
      ((sheafCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) ⋙
          Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochainUnit
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal)) (.up ℤ))
      (isoWhiskerRight ((globalSections_forget_iso X).mapHomologicalComplex (.up ℤ))
        DerivedCategory.Q) ≪≫
    derivedSections_forget_iso X

/-- The unbounded coefficient comparison preserves the original cochain unit,
including the native exact-functor/localization factor. -/
theorem derivedSections_forget_iso_unit :
    ((sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)) ⋙
        Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}).rightDerivedFunctorCochainUnit ≫
        whiskerLeft DerivedCategory.Q (derivedSections_forget_iso X).hom =
      Functor.rightDerivedCochainPrecompositionUnit
        (sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat))
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Functor.rightDerivedCochainPrecompositionIso_unit _ _
    (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction)

/-- The comparison for the derived ordinary composite preserves its cochain unit
through the canonical comparison of global sections with coefficient forgetting. -/
theorem moduleDerivedSections_forget_iso_unit_app
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal)) ℤ) :
    (Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
      forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat).rightDerivedFunctorCochainUnit.app K ≫
        (moduleDerivedSections_forget_iso X).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (((globalSections_forget_iso X).hom.mapHomologicalComplex
        (.up ℤ)).app K) ≫
          (Functor.rightDerivedCochainPrecompositionUnit
            (sheafCompose X.smallEtaleTopology
              (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat))
            (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u})).app K := by
  let H := Sheaf.Γ X.smallEtaleTopology (ModuleCat.{u} TwoLocal) ⋙
    forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat
  let T := sheafCompose X.smallEtaleTopology
    (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat) ⋙
      Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u}
  let e := rightDerivedNatIso H.rightDerivedFunctorCochain T.rightDerivedFunctorCochain
    H.rightDerivedFunctorCochainUnit T.rightDerivedFunctorCochainUnit
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} TwoLocal)) (.up ℤ))
    (isoWhiskerRight ((globalSections_forget_iso X).mapHomologicalComplex (.up ℤ))
      DerivedCategory.Q)
  let c := derivedSections_forget_iso X
  have he : H.rightDerivedFunctorCochainUnit.app K ≫ e.hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (((globalSections_forget_iso X).hom.mapHomologicalComplex
        (.up ℤ)).app K) ≫ T.rightDerivedFunctorCochainUnit.app K :=
    rightDerivedNatTrans_app _ _ _ _ _
      (whiskerRight ((globalSections_forget_iso X).hom.mapHomologicalComplex (.up ℤ))
        DerivedCategory.Q) K
  calc
    H.rightDerivedFunctorCochainUnit.app K ≫
        (moduleDerivedSections_forget_iso X).hom.app (DerivedCategory.Q.obj K) =
        (H.rightDerivedFunctorCochainUnit.app K ≫ e.hom.app (DerivedCategory.Q.obj K)) ≫
          c.hom.app (DerivedCategory.Q.obj K) := (Category.assoc _ _ _).symm
    _ = (DerivedCategory.Q.map (((globalSections_forget_iso X).hom.mapHomologicalComplex
        (.up ℤ)).app K) ≫ T.rightDerivedFunctorCochainUnit.app K) ≫
          c.hom.app (DerivedCategory.Q.obj K) := by rw [he]
    _ = _ := by
      rw [Category.assoc]
      exact congrArg
        (fun f => DerivedCategory.Q.map (((globalSections_forget_iso X).hom.mapHomologicalComplex
          (.up ℤ)).app K) ≫ f)
        (NatTrans.congr_app (derivedSections_forget_iso_unit X) K)

/-- An actual additive coefficient transformation commutes with the same
unit-preserving unbounded comparison. No isomorphism of the transformation
or exactness of its target functor is needed. -/
theorem derivedSections_forget_iso_coefficient
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u})
    [G.Additive] (α : Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u} ⟶ G) :
    (whiskerLeft
      (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat))
      α).rightDerivedFunctorCochain ≫
        (Functor.rightDerivedCochainPrecompositionIso _ G
          (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction)).hom =
      (derivedSections_forget_iso X).hom ≫
        whiskerLeft (sheafCompose X.smallEtaleTopology
          (forget₂ (ModuleCat.{u} TwoLocal) AddCommGrpCat)).mapDerivedCategory
          α.rightDerivedFunctorCochain :=
  Functor.rightDerivedCochainPrecompositionIso_coefficient _ _
    (Sheaf.adjunction X.smallEtaleTopology coefficientAdjunction) α

end AlgebraicGeometry.Scheme.TwoLocalCoefficient
