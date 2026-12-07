/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.RestrictionUnboundedNoninjectiveData
public import MathlibExt.Algebra.Homology.ExactLimitModelHomologyValues
public import MathlibExt.Algebra.Homology.ZeroFamilyConstantValues

/-!
# Nonzero unbounded Rlim restriction values with noninjective images

Use the actual chosen injective F2-module in every integer degree and
the existing public zero-family construction. The original constant
system complex is K-injective by the public varying-single product proof.
Its restricted coefficient stages are the genuine noninjective integer
module from the original extension obstruction.

The new mapped-system unit computation still computes Rlim. Actual native
homology factors and the original constant-limit projection identify both
unbounded derived orders with the restricted module in every degree. The
fully localized comparison retains the original included unit-one element
under these independently earned source and target charts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace RestrictionUnboundedLimitValues

open RestrictionUnboundedNoninjectiveData

abbrev X (_ : ℤ) : C := J
abbrev I := ZeroFamilyConstantModels.complex X

local instance : HasDerivedCategory C := HasDerivedCategory.standard
local instance : HasDerivedCategory D := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ C) := HasDerivedCategory.standard
local instance : HasDerivedCategory (ℕᵒᵖ ⥤ D) := HasDerivedCategory.standard
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower
local instance : CountableAB4Star (ℕᵒᵖ ⥤ C) where
  ofShape J := by infer_instance
local instance degree_injective (q : ℤ) : Injective (I.X q) :=
  SequentialConstantAdjunction.constant_injective J
local instance : I.IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective (ZeroFamilyConstantModels.family X)

abbrev H (q : ℤ) := ExactLimitModelHomologyValues.H (D := D) q
abbrev left := UnboundedExactLimitCoefficientDescent.left F
abbrev right := UnboundedExactLimitCoefficientDescent.right F

/-- The source chart is the actual constant-limit projection and the
original left native unit homology factor. -/
def leftValueIso (q : ℤ) : (H q).obj (left.obj (DerivedCategory.Q.obj I)) ≅ E :=
  ExactLimitModelHomologyValues.leftHomologyIso F I q ≪≫
    ZeroFamilyConstantValues.sourceHomologyIso (F := F) X q

/-- The target chart uses the actual mapped-system native unit and
the earned ordinary limit preservation map, independently of the output comparison. -/
def rightValueIso (q : ℤ) : (H q).obj (right.obj (DerivedCategory.Q.obj I)) ≅ E :=
  ExactLimitModelHomologyValues.rightHomologyIso F I q ≪≫
    ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) q).mapIso
      ((NatIso.mapHomologicalComplex (AbelianInverseSystemCoefficients.limitIso F)
        (ComplexShape.up ℤ)).app I)).symm ≪≫
    ZeroFamilyConstantValues.sourceHomologyIso (F := F) X q

@[reassoc]
theorem comparison_value (q : ℤ) :
    (H q).map ((UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I)) ≫
        (rightValueIso q).hom = (leftValueIso q).hom := by
  dsimp only [rightValueIso, leftValueIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  rw [← Category.assoc, ExactLimitModelHomologyValues.comparison_value]
  have hs : ((ExactLimitStrictCoefficientSquare.ordinary F).mapHomologicalComplex
      (ComplexShape.up ℤ)).app I =
    ((NatIso.mapHomologicalComplex (AbelianInverseSystemCoefficients.limitIso F)
      (ComplexShape.up ℤ)).app I).hom := rfl
  rw [hs]
  simp only [Category.assoc, ← homologyMap_comp, Iso.hom_inv_id_app,
    homologyMap_id, Category.id_comp]

def leftClass (q : ℤ) : (H q).obj (left.obj (DerivedCategory.Q.obj I)) :=
  (leftValueIso q).inv.hom element

def rightClass (q : ℤ) : (H q).obj (right.obj (DerivedCategory.Q.obj I)) :=
  ((H q).map ((UnboundedExactLimitCoefficientDescent.comparison F).app
    (DerivedCategory.Q.obj I))).hom (leftClass q)

theorem leftClass_read (q : ℤ) : (leftValueIso q).hom.hom (leftClass q) = element :=
  ModuleCat.hom_inv_apply _ _

theorem rightClass_read (q : ℤ) : (rightValueIso q).hom.hom (rightClass q) = element := by
  change ((H q).map ((UnboundedExactLimitCoefficientDescent.comparison F).app
      (DerivedCategory.Q.obj I)) ≫ (rightValueIso q).hom).hom (leftClass q) = _
  rw [comparison_value]
  exact leftClass_read q

theorem rightClass_ne_zero (q : ℤ) : rightClass q ≠ 0 := by
  intro h
  exact element_ne_zero (by rw [← rightClass_read q, h, map_zero])

/-- The literal coefficient stages fail injectivity over Z; this
failure is not hidden in a supplied model-isomorphism hypothesis. -/
theorem restricted_stage_not_injective (q : ℤ) (n : ℕ) :
    ¬ Injective ((((AbelianInverseSystemCoefficients.complexes F).obj I).X q).obj (op n)) :=
  image_not_injective

example : IsIso (AbelianInverseSystemDerivedLimit.unit
    ((AbelianInverseSystemCoefficients.complexes F).obj I)) :=
  ExactSystemCoefficientUnits.mapped_Rlim_unit_isIso F I

example : IsIso ((ExactLimitDerivedUnits.rightUnit F).app I) :=
  ExactLimitModelHomologyValues.rightUnit_isIso F I

end RestrictionUnboundedLimitValues
