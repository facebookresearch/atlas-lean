/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExtTest.Algebra.Homology.RestrictionUnboundedLimitValues
public import MathlibExt.Algebra.Homology.ZeroFamilyConstantValueMaps

/-!
# Actual unbounded derived-arrow restriction readouts

The original degree-zero projector of the all-integer injective zero
family acts as identity in degree zero and as zero in every other degree.
The new native unit computations fix these values for the actual derived
maps in both coefficient-limit orders. Naturality of the fully localized
comparison gives the same projector after restriction.

The independently computed nonzero degree-zero class is retained, while
the nonzero degree-one class is killed. These literal native readouts
distinguish the actual derived arrow from both the zero and identity maps;
the target coefficient stages remain noninjective over the integers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite CochainComplex

namespace RestrictionUnboundedLimitMaps

open RestrictionUnboundedNoninjectiveData RestrictionUnboundedLimitValues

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

def degreeMap (q : ℤ) : J ⟶ J := if q = 0 then 𝟙 J else 0
def projector : I ⟶ I := ZeroFamilyConstantMaps.map degreeMap

@[reassoc]
theorem left_projector_value (q : ℤ) :
    (H q).map (left.map (DerivedCategory.Q.map projector)) ≫ (leftValueIso q).hom =
      (leftValueIso q).hom ≫ F.map (degreeMap q) := by
  dsimp only [leftValueIso, Iso.trans_hom]
  rw [← Category.assoc, ExactLimitModelHomologyValues.leftHomologyIso_naturality,
    Category.assoc, ZeroFamilyConstantValueMaps.sourceHomologyIso_naturality]
  simp only [Category.assoc]

@[reassoc]
theorem right_projector_value (q : ℤ) :
    (H q).map (right.map (DerivedCategory.Q.map projector)) ≫ (rightValueIso q).hom =
      (rightValueIso q).hom ≫ F.map (degreeMap q) := by
  apply (cancel_epi ((H q).map
    ((UnboundedExactLimitCoefficientDescent.comparison F).app (DerivedCategory.Q.obj I)))).1
  rw [← Functor.map_comp_assoc,
    ← (UnboundedExactLimitCoefficientDescent.comparison F).naturality,
    Functor.map_comp]
  simp only [Category.assoc]
  rw [comparison_value, comparison_value_assoc]
  exact left_projector_value q

theorem left_projector_homology (q : ℤ) :
    (H q).map (left.map (DerivedCategory.Q.map projector)) =
      if q = 0 then 𝟙 _ else 0 := by
  apply (cancel_mono (leftValueIso q).hom).1
  rw [left_projector_value]
  by_cases h : q = 0
  · simp only [degreeMap, h, if_pos, F.map_id, Category.comp_id, Category.id_comp]
  · simp only [degreeMap, h, if_neg, F.map_zero, comp_zero, zero_comp]

theorem right_projector_homology (q : ℤ) :
    (H q).map (right.map (DerivedCategory.Q.map projector)) =
      if q = 0 then 𝟙 _ else 0 := by
  apply (cancel_mono (rightValueIso q).hom).1
  rw [right_projector_value]
  by_cases h : q = 0
  · simp only [degreeMap, h, if_pos, F.map_id, Category.comp_id, Category.id_comp]
  · simp only [degreeMap, h, if_neg, F.map_zero, comp_zero, zero_comp]

theorem rightClass_zero_retained :
    ((H 0).map (right.map (DerivedCategory.Q.map projector))).hom (rightClass 0) = rightClass 0 := by
  rw [right_projector_homology, if_pos rfl]
  rfl

theorem rightClass_one_killed :
    ((H 1).map (right.map (DerivedCategory.Q.map projector))).hom (rightClass 1) = 0 := by
  rw [right_projector_homology, if_neg (by decide : (1 : ℤ) ≠ 0)]
  rfl

example : ((H 0).map (right.map (DerivedCategory.Q.map projector))).hom (rightClass 0) ≠ 0 := by
  rw [rightClass_zero_retained]
  exact rightClass_ne_zero 0

example : (𝟙 ((H 1).obj (right.obj (DerivedCategory.Q.obj I)))).hom (rightClass 1) ≠ 0 :=
  rightClass_ne_zero 1

end RestrictionUnboundedLimitMaps
