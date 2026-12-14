/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftTor
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExtNaturality

/-!
# Actual presentation maps on first principal left Tor

The original left regular arrows are right multiplication by `r` and `s`.
Their square is `r*b=a*s`, giving the existing quotient map `R/Ra → R/Rb`.
The native first derived balanced tensor map carries an annihilated right
coefficient `m` to `(op r) • m`. Its connecting reader uses the first
presentation component. The second component supplies the annihilator equation.

Successive presentation parameters are `(r*t,s*u)`. All maps are actual
native cokernel, derived-functor or existing annihilator maps, and arbitrary
right-linear coefficient transformations commute with them.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta MulOpposite

namespace ModuleCat.RegularElement

universe u v

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} Rᵐᵒᵖ)

/-- The native covariant first left-Tor map induced by the existing principal quotient map. -/
abbrev principalLeftTorPresentationMap (a b r s : R) (h : r * b = a * s) :
    (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
        (leftQuotient.{u, v} R a) ⟶
      (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
        (leftQuotient.{u, v} R b) :=
  (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).map
    (leftQuotientMap R a b r s h)

/-- The actual identity presentation induces the native identity map. -/
@[simp]
theorem principalLeftTorPresentationMap_id (a : R) :
    principalLeftTorPresentationMap R M a a 1 1 (by rw [one_mul, mul_one]) = 𝟙 _ := by
  simp only [principalLeftTorPresentationMap, leftQuotientMap, op_one,
    principalQuotientMap_id, Functor.map_id]

/-- Native left-Tor maps retain the original ordered presentation composition. -/
theorem principalLeftTorPresentationMap_comp (a b c r s t q : R)
    (h : r * b = a * s) (h' : t * c = b * q) :
    principalLeftTorPresentationMap R M a b r s h ≫
        principalLeftTorPresentationMap R M b c t q h' =
      principalLeftTorPresentationMap R M a c (r * t) (s * q)
        (leftPresentation_comp_condition R a b c r s t q h h') := by
  simp only [principalLeftTorPresentationMap, ← Functor.map_comp, leftQuotientMap_comp]

/-- The actual right action of the first component preserves the target annihilator. -/
theorem principalLeftPresentation_right_smul_zero (a b r s : R)
    (h : r * b = a * s) (m : M) (hm : op a • m = 0) :
    op b • (op r • m) = 0 := by
  rw [← mul_smul, ← op_mul, h, op_mul, mul_smul, hm, smul_zero]

/-- The native first left-Tor map retains the original unit-normalized connecting map. -/
@[reassoc]
theorem principalLeftTorPresentationMap_delta (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) :
    principalLeftTorPresentationMap R M a b r s h ≫
        projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
          (leftSequence R b) (leftSequence_shortExact R b hb) =
      projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
          (leftSequence R a) (leftSequence_shortExact R a ha) ≫
        ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map
          (leftDifferential.{u, v} R r) := by
  exact projectivePresentationDelta_naturality
    (F := (ModuleCat.BalancedTensor.groupBifunctor R).obj M)
    (S := leftSequence R a) (hS := leftSequence_shortExact R a ha)
    (S' := leftSequence R b) (hS' := leftSequence_shortExact R b hb)
    (φ := leftPresentationMorphism R a b r s h)

/-- The actual first left-Tor map is right multiplication by the first component. -/
@[reassoc]
theorem principalLeftTorPresentationMap_annihilator (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) :
    principalLeftTorPresentationMap R M a b r s h ≫ (principalLeftTorOneIso R M b hb).hom =
      (principalLeftTorOneIso R M a ha).hom ≫
        principalAnnihilatorPresentationMap Rᵐᵒᵖ M (op a) (op b) (op r) (op s)
          (leftPresentation_op_condition R a b r s h).symm := by
  let A := principalAnnihilatorPresentationMap Rᵐᵒᵖ M (op a) (op b) (op r) (op s)
    (leftPresentation_op_condition R a b r s h).symm
  have hA : A ≫ annihilatorInclusion Rᵐᵒᵖ M (op b) =
      annihilatorInclusion Rᵐᵒᵖ M (op a) ≫
        AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op r) M) := by
    ext m
    rfl
  apply (cancel_mono (annihilatorInclusion Rᵐᵒᵖ M (op b))).1
  change principalLeftTorPresentationMap R M a b r s h ≫
      ((principalLeftTorOneIso R M b hb).hom ≫ annihilatorInclusion Rᵐᵒᵖ M (op b)) =
    (principalLeftTorOneIso R M a ha).hom ≫ (A ≫ annihilatorInclusion Rᵐᵒᵖ M (op b))
  rw [principalLeftTorOneIso_hom_inclusion, hA, ← Category.assoc,
    principalLeftTorOneIso_hom_inclusion]
  change principalLeftTorPresentationMap R M a b r s h ≫
      (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
        (leftSequence R b) (leftSequence_shortExact R b hb) ≫
          (regularLeftTensorUnitIso R M).hom) =
    (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
      (leftSequence R a) (leftSequence_shortExact R a ha) ≫
        (regularLeftTensorUnitIso R M).hom) ≫
          AddCommGrpCat.ofHom (coefficientAction Rᵐᵒᵖ (op r) M)
  calc
    _ = (principalLeftTorPresentationMap R M a b r s h ≫
        projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
          (leftSequence R b) (leftSequence_shortExact R b hb)) ≫
            (regularLeftTensorUnitIso R M).hom := (Category.assoc _ _ _).symm
    _ = (projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
        (leftSequence R a) (leftSequence_shortExact R a ha) ≫
          ((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map (leftDifferential R r)) ≫
            (regularLeftTensorUnitIso R M).hom := by
      rw [principalLeftTorPresentationMap_delta]
    _ = projectivePresentationDelta ((ModuleCat.BalancedTensor.groupBifunctor R).obj M)
        (leftSequence R a) (leftSequence_shortExact R a ha) ≫
          (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).map (leftDifferential R r) ≫
            (regularLeftTensorUnitIso R M).hom) := Category.assoc _ _ _
    _ = _ := by rw [regularLeftTensorUnitIso_differential, Category.assoc]

/-- The scalar reader of the actual presentation map uses the first component. -/
theorem principalLeftTorPresentationMap_read (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b)
    (x : (((ModuleCat.BalancedTensor.groupBifunctor R).obj M).leftDerived 1).obj
      (leftQuotient.{u, v} R a)) :
    ((principalLeftTorOneIso R M b hb).hom
      (principalLeftTorPresentationMap R M a b r s h x)).val =
        op r • ((principalLeftTorOneIso R M a ha).hom x).val := by
  have hh := ConcreteCategory.congr_hom
    (principalLeftTorPresentationMap_annihilator R M a b r s h ha hb) x
  exact congrArg Subtype.val hh

/-- Actual presentation maps carry original annihilated coefficients by right multiplication. -/
theorem principalLeftTorPresentationMap_class (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) (m : M) (hm : op a • m = 0) :
    principalLeftTorPresentationMap R M a b r s h
        (principalLeftTorOneClass R M a ha m hm) =
      principalLeftTorOneClass R M b hb (op r • m)
        (principalLeftPresentation_right_smul_zero R M a b r s h m hm) := by
  apply (AddCommGrpCat.mono_iff_injective (principalLeftTorOneIso R M b hb).hom).1
    (by infer_instance)
  rw [principalLeftTorOneClass_read]
  have hh := ConcreteCategory.congr_hom
    (principalLeftTorPresentationMap_annihilator R M a b r s h ha hb)
      (principalLeftTorOneClass R M a ha m hm)
  simpa only [AddCommGrpCat.comp_apply, principalLeftTorOneClass_read,
    principalAnnihilatorPresentationMap_apply] using hh

/-- Native coefficient transformations commute with the actual principal left presentation map. -/
@[reassoc]
theorem principalLeftTorPresentationMap_coefficient (a b r s : R) (h : r * b = a * s)
    {M' : ModuleCat.{max u v} Rᵐᵒᵖ} (g : M ⟶ M') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
        (leftQuotient.{u, v} R a) ≫ principalLeftTorPresentationMap R M' a b r s h =
      principalLeftTorPresentationMap R M a b r s h ≫
        (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).app
          (leftQuotient.{u, v} R b) :=
  ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).map g) 1).naturality
    (leftQuotientMap R a b r s h)).symm

end ModuleCat.RegularElement
