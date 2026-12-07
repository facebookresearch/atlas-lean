/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialAdjointModelData
public import MathlibExt.Algebra.Homology.AdjointDerivedComposition

/-!
# Earned sequential Rlim transport through derived right coefficients

Let F : C→D be the additive right adjoint of an exact additive left adjoint.
Both coefficient categories are abelian with enough injectives and exact
countable products. The native ordinary limit comparison is an isomorphism
because F preserves limits. The actual native derived comparison of those
ordinary functors has the original cochain coefficient maps.

Strict inverse limit and pointwise F each transport actual K-injective models
through their exact left adjoints. The two native composition comparisons
therefore compare RF after Rlim in C with Rlim in D after derived pointwise F. The original composed
units commute with this comparison. No desired equivalence or statement that
F preserves all original quasi-isomorphisms is a mathematical input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialDerivedAdjointComparison

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  [HasDerivedCategory (ℕᵒᵖ ⥤ C)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : HasLimitsOfShape ℕᵒᵖ D := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance : CountableAB4Star (ℕᵒᵖ ⥤ D) where
  ofShape J := by infer_instance
local instance : PreservesFiniteLimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteLimits
local instance : PreservesFiniteColimits (SequentialAdjointModelData.constant (C := C)) :=
  SequentialAdjointModelData.constant_preservesFiniteColimits
local instance : PreservesFiniteLimits (SequentialAdjointModelData.leftSystems (L := L)) :=
  preservesFiniteLimits_of_evaluation _ (fun n => by
    change PreservesFiniteLimits (((evaluation ℕᵒᵖ D).obj n) ⋙ L)
    infer_instance)
local instance : PreservesFiniteColimits (SequentialAdjointModelData.leftSystems (L := L)) :=
  preservesFiniteColimits_of_evaluation _ (fun n => by
    change PreservesFiniteColimits (((evaluation ℕᵒᵖ D).obj n) ⋙ L)
    infer_instance)

abbrev limC := SequentialAdjointModelData.limitFunctor (C := C)
abbrev limD := SequentialAdjointModelData.limitFunctor (C := D)
abbrev sysF := SequentialAdjointModelData.systems (F := F)
abbrev RF := UnboundedRightDerived.functor F
abbrev RsysF := UnboundedRightDerived.functor (sysF (F := F))
abbrev RlimC := AbelianInverseSystemDerivedLimit.derivedLimit (C := C)
abbrev RlimD := AbelianInverseSystemDerivedLimit.derivedLimit (C := D)

/-- The generic native right-derived construction is the very same
original native Rlim functor, with identical localization and units. -/
theorem native_Rlim_agrees : UnboundedRightDerived.functor (limC (C := C)) = RlimC (C := C) := rfl

def cochainCoefficientIso :
    (limC (C := C) ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (sysF (F := F) ⋙ limD (D := D)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.mapHomologicalComplex (SequentialAdjointModelData.limitIso adj) (ComplexShape.up ℤ)

def strictCoefficientIso : UnboundedRightDerived.strictQ (limC (C := C) ⋙ F) ≅
    UnboundedRightDerived.strictQ (sysF (F := F) ⋙ limD (D := D)) :=
  isoWhiskerRight (cochainCoefficientIso adj) DerivedCategory.Q

/-- The actual native derived natural isomorphism of the original
ordinary limit-preservation map is used, rather than a chosen output map. -/
def derivedCoefficientIso : UnboundedRightDerived.functor (limC (C := C) ⋙ F) ≅
    UnboundedRightDerived.functor (sysF (F := F) ⋙ limD (D := D)) :=
  Functor.rightDerivedNatIso _ _ (UnboundedRightDerived.unitNat (limC (C := C) ⋙ F))
    (UnboundedRightDerived.unitNat (sysF (F := F) ⋙ limD (D := D)))
    (UnboundedInjectiveModels.W (C := ℕᵒᵖ ⥤ C)) (strictCoefficientIso adj)

def leftCompositionIso : UnboundedRightDerived.functor (limC (C := C) ⋙ F) ≅
    RlimC (C := C) ⋙ RF (F := F) := by
  change UnboundedRightDerived.functor (limC (C := C) ⋙ F) ≅
    UnboundedRightDerived.functor (limC (C := C)) ⋙ UnboundedRightDerived.functor F
  exact AdjointDerivedComposition.comparisonIso (SequentialAdjointModelData.limitAdjunction (C := C)) F

def rightCompositionIso : UnboundedRightDerived.functor (sysF (F := F) ⋙ limD (D := D)) ≅
    RsysF (F := F) ⋙ RlimD (D := D) := by
  change UnboundedRightDerived.functor (sysF (F := F) ⋙ limD (D := D)) ≅
    UnboundedRightDerived.functor (sysF (F := F)) ⋙ UnboundedRightDerived.functor (limD (D := D))
  exact AdjointDerivedComposition.comparisonIso (SequentialAdjointModelData.systemsAdjunction adj)
    (limD (D := D))

/-- This is the earned composite of the actual native composition and
ordinary coefficient-limit derived comparisons. -/
def comparison : RlimC (C := C) ⋙ RF (F := F) ≅ RsysF (F := F) ⋙ RlimD (D := D) :=
  (leftCompositionIso (F := F)).symm ≪≫ derivedCoefficientIso adj ≪≫ rightCompositionIso adj

abbrev leftUnit := UnboundedRightDerivedComposition.unitNat (limC (C := C)) F
abbrev rightUnit := UnboundedRightDerivedComposition.unitNat (sysF (F := F)) (limD (D := D))

@[reassoc]
theorem leftUnit_inverse_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (leftUnit (F := F)).app I ≫ (leftCompositionIso (F := F)).inv.app (DerivedCategory.Q.obj I) =
      UnboundedRightDerived.unit (limC (C := C) ⋙ F) I := by
  apply (cancel_mono ((leftCompositionIso (F := F)).hom.app (DerivedCategory.Q.obj I))).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (NatTrans.congr_app (AdjointDerivedComposition.unit_comparisonNat
    (F := limC (C := C)) F) I).symm

@[reassoc]
theorem derivedCoefficient_unit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    UnboundedRightDerived.unit (limC (C := C) ⋙ F) I ≫
        (derivedCoefficientIso adj).hom.app (DerivedCategory.Q.obj I) =
      (strictCoefficientIso adj).hom.app I ≫
        UnboundedRightDerived.unit (sysF (F := F) ⋙ limD (D := D)) I :=
  Functor.rightDerivedNatTrans_app _ _ _ _ _ _ I

@[reassoc]
theorem rightUnit_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    UnboundedRightDerived.unit (sysF (F := F) ⋙ limD (D := D)) I ≫
        (rightCompositionIso adj).hom.app (DerivedCategory.Q.obj I) =
      (rightUnit (F := F)).app I :=
  NatTrans.congr_app (AdjointDerivedComposition.unit_comparisonNat
    (F := sysF (F := F)) (limD (D := D))) I

/-- The original composed native units commute with the earned comparison
through the original actual coefficient-limit map. -/
@[reassoc]
theorem unit_factor :
    leftUnit (F := F) ≫ Functor.whiskerLeft DerivedCategory.Q (comparison adj).hom =
      (strictCoefficientIso adj).hom ≫ rightUnit (F := F) := by
  ext I
  change (leftUnit (F := F)).app I ≫
      ((leftCompositionIso (F := F)).inv.app (DerivedCategory.Q.obj I) ≫
        (derivedCoefficientIso adj).hom.app (DerivedCategory.Q.obj I) ≫
        (rightCompositionIso adj).hom.app (DerivedCategory.Q.obj I)) = _
  calc
    _ = (((leftUnit (F := F)).app I ≫
        (leftCompositionIso (F := F)).inv.app (DerivedCategory.Q.obj I)) ≫
        (derivedCoefficientIso adj).hom.app (DerivedCategory.Q.obj I)) ≫
        (rightCompositionIso adj).hom.app (DerivedCategory.Q.obj I) := by
      simp only [Category.assoc]
    _ = (UnboundedRightDerived.unit (limC (C := C) ⋙ F) I ≫
        (derivedCoefficientIso adj).hom.app (DerivedCategory.Q.obj I)) ≫
        (rightCompositionIso adj).hom.app (DerivedCategory.Q.obj I) := by
      rw [leftUnit_inverse_factor]
    _ = ((strictCoefficientIso adj).hom.app I ≫
        UnboundedRightDerived.unit (sysF (F := F) ⋙ limD (D := D)) I) ≫
        (rightCompositionIso adj).hom.app (DerivedCategory.Q.obj I) := by
      rw [derivedCoefficient_unit_factor]
    _ = _ := by rw [Category.assoc, rightUnit_factor]

@[reassoc]
theorem comparison_naturality {X Y : DerivedCategory (ℕᵒᵖ ⥤ C)} (f : X ⟶ Y) :
    (RF (F := F)).map ((RlimC (C := C)).map f) ≫ (comparison adj).hom.app Y =
      (comparison adj).hom.app X ≫ (RlimD (D := D)).map ((RsysF (F := F)).map f) :=
  (comparison adj).hom.naturality f

end CochainComplex.SequentialDerivedAdjointComparison
