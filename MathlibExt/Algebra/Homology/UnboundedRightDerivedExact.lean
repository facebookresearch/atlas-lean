/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerivedNatTrans
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Exact coefficient functors and the native unbounded derived assignment

For an exact additive functor, native derived localization already gives
its functor on derived categories. The original native factor is an actual
isomorphism on the constructed injective models. Generic model derivability
therefore makes this same exact functor a right-derived functor, and native
uniqueness earns its comparison with the unbounded derived assignment.

The comparison retains the actual native unit and the original cochain
coefficient map. A natural transformation between exact coefficient functors
commutes with the earned comparison. Exactness, rather than a supplied
computation isomorphism, also gives computation on every original complex.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerivedExact

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : (UnboundedInjectiveModels.localizer (C := C)).IsRightDerivabilityStructure :=
  UnboundedInjectiveModelLocalization.isRightDerivabilityStructure

/-- This is the inverse of the original native exact-functor factor. -/
abbrev nativeUnit : UnboundedRightDerived.strictQ F ⟶ DerivedCategory.Q ⋙ F.mapDerivedCategory :=
  F.mapDerivedCategoryFactors.inv

/-- Generic model derivability and the actual native factor earn the exact
functor's right-derived universal property on the full unbounded category. -/
theorem native_isRightDerived : F.mapDerivedCategory.IsRightDerivedFunctor (nativeUnit F)
    (UnboundedInjectiveModels.W (C := C)) :=
  (UnboundedRightDerived.modelsDerive F).isRightDerivedFunctor_of_isIso
    (nativeUnit F) (fun _ => inferInstance)

/-- The map is the actual native universal right-derived descent. -/
def comparison : UnboundedRightDerived.functor F ⟶ F.mapDerivedCategory :=
  (UnboundedRightDerived.functor F).rightDerivedDesc (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) F.mapDerivedCategory (nativeUnit F)

instance comparison_isIso : IsIso (comparison F) :=
  ((UnboundedRightDerived.functor F).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (UnboundedRightDerived.unitNat F) (UnboundedInjectiveModels.W (C := C))
    F.mapDerivedCategory (nativeUnit F)).mp (native_isRightDerived F)

def comparisonIso : UnboundedRightDerived.functor F ≅ F.mapDerivedCategory := asIso (comparison F)

@[reassoc]
theorem unit_comparison (I : CochainComplex C ℤ) :
    UnboundedRightDerived.unit F I ≫ (comparison F).app (DerivedCategory.Q.obj I) =
      F.mapDerivedCategoryFactors.inv.app I :=
  (UnboundedRightDerived.functor F).rightDerived_fac_app (UnboundedRightDerived.unitNat F)
    (UnboundedInjectiveModels.W (C := C)) F.mapDerivedCategory (nativeUnit F) I

/-- Exactness earns invertibility of the original unit even when the
original complex is neither bounded nor K-injective. -/
theorem unit_isIso (I : CochainComplex C ℤ) : IsIso (UnboundedRightDerived.unit F I) :=
  IsIso.of_isIso_fac_right (unit_comparison F I)

def computationIso (I : CochainComplex C ℤ) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (UnboundedRightDerived.functor F).obj (DerivedCategory.Q.obj I) := by
  haveI := unit_isIso F I
  exact asIso (UnboundedRightDerived.unit F I)

@[reassoc]
theorem computationIso_comparison (I : CochainComplex C ℤ) :
    (computationIso F I).hom ≫ (comparisonIso F).hom.app (DerivedCategory.Q.obj I) =
      F.mapDerivedCategoryFactors.inv.app I := unit_comparison F I

/-- The native factor records the original cochain map under the exact
comparison; no map is selected after passing to the derived category. -/
@[reassoc]
theorem comparison_naturality {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map f) ≫
        (comparison F).app (DerivedCategory.Q.obj J) =
      (comparison F).app (DerivedCategory.Q.obj I) ≫
        F.mapDerivedCategory.map (DerivedCategory.Q.map f) :=
  (comparison F).naturality (DerivedCategory.Q.map f)

variable {F} {G : C ⥤ D} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The universal unbounded coefficient map agrees with the original
native exact-functor map under the earned comparison. -/
@[reassoc]
theorem coefficient_comparison (τ : F ⟶ G) :
    comparison F ≫ τ.mapDerivedCategory =
      UnboundedRightDerivedNatTrans.map τ ≫ comparison G := by
  apply (UnboundedRightDerived.functor F).rightDerived_ext
    (UnboundedRightDerived.unitNat F) (UnboundedInjectiveModels.W (C := C))
    G.mapDerivedCategory
  ext I
  change UnboundedRightDerived.unit F I ≫
      ((comparison F).app (DerivedCategory.Q.obj I) ≫
        τ.mapDerivedCategory.app (DerivedCategory.Q.obj I)) =
    UnboundedRightDerived.unit F I ≫
      ((UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj I) ≫
        (comparison G).app (DerivedCategory.Q.obj I))
  calc
    _ = F.mapDerivedCategoryFactors.inv.app I ≫
        τ.mapDerivedCategory.app (DerivedCategory.Q.obj I) := by
      rw [← Category.assoc, unit_comparison]
    _ = DerivedCategory.Q.map ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        G.mapDerivedCategoryFactors.inv.app I := by
      rw [τ.mapDerivedCategory_app_Q_obj]
      simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    _ = _ := by
      rw [← Category.assoc, UnboundedRightDerivedNatTrans.unit_factor,
        Category.assoc, unit_comparison]

@[reassoc]
theorem coefficient_comparison_app (τ : F ⟶ G) (X : DerivedCategory C) :
    (comparison F).app X ≫ τ.mapDerivedCategory.app X =
      (UnboundedRightDerivedNatTrans.map τ).app X ≫ (comparison G).app X :=
  NatTrans.congr_app (coefficient_comparison τ) X

end CochainComplex.UnboundedRightDerivedExact
