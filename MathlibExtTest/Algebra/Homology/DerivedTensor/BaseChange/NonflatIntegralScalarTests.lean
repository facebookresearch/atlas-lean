/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedProjection
import MathlibExt.Algebra.Homology.DerivedTensor.PrincipalTor
import Mathlib.Algebra.Module.Opposite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
meta import Lean.Elab.Tactic.Omega

/-!
# Actual nonflat integral scalar base change

The scalar map ℤ→ℤ/2ℤ is represented on commutative opposite rings. The actual regular-by-two
projective resolution of ℤ/2ℤ remains projective after scalar extension, but its differential
becomes zero. Its extended complex has a nonzero H⁻¹ class detected by 1 modulo2.

The ordinary extended augmentation has a degree-zero single-complex target, so it cannot be
a quasi-isomorphism. The base-change tensor API nevertheless uses the actual extended
projective complex and the full-derived coefficient projection formula. No target-scalar
flatness or extended-augmentation QI is assumed.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open scoped TensorProduct ModuleCat.ChangeOfRings

namespace MathlibExtTest.DerivedTensor.BaseChange.NonflatIntegral

private abbrev R := ℤᵐᵒᵖ
private abbrev S := (ZMod 2)ᵐᵒᵖ
private abbrev CR := ModuleCat.{0} R
private abbrev CS := ModuleCat.{0} S
private def scalarMap : R →+* S := (Int.castRingHom (ZMod 2)).op
private abbrev U : CR := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev Y : CR := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2

private theorem twoRegular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private abbrev Q := ModuleCat.RegularElement.projectiveResolution.{0, 0} ℤ 2 twoRegular
private abbrev P := Q.cochainComplex
private abbrev E := ModuleCat.DerivedTensor.BaseChange.extendModules.{0, 0, 0} scalarMap

local instance : E.Additive := ModuleCat.DerivedTensor.BaseChange.extendModules_additive scalarMap

private abbrev K := (ModuleCat.DerivedTensor.BaseChange.extension scalarMap).obj P
private abbrev scalarModule : CR := (ModuleCat.restrictScalars scalarMap).obj (𝟙_ CS)

private theorem scalarModule_not_flat : ¬ Module.Flat R scalarModule := by
  intro h
  letI : Module.Flat R scalarModule := h
  have hr : IsRegular (op (2 : ℤ) : R) :=
    ⟨by intro x y h; exact mul_left_cancel₀ (by decide : (op (2 : ℤ) : R) ≠ 0) h,
     by intro x y h; exact mul_right_cancel₀ (by decide : (op (2 : ℤ) : R) ≠ 0) h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := scalarModule) hr
  have hz : (op (2 : ℤ) : R) • (op (1 : ZMod 2) : scalarModule) =
      (op (2 : ℤ) : R) • (0 : scalarModule) := by
    apply MulOpposite.unop_injective
    decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg MulOpposite.unop (hi hz))

private theorem regular_d_scalar : ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 2 =
    (op (2 : ℤ) : R) • (𝟙 U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  apply ULift.ext
  exact mul_comm _ _

private theorem extended_regular_d_zero :
    E.map (ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 2) = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro u
  rw [ModuleCat.ExtendScalars.map_tmul, regular_d_scalar]
  change (1 : S) ⊗ₜ[R,scalarMap] ((op (2 : ℤ) : R) • u) = 0
  rw [← TensorProduct.smul_tmul']
  change (scalarMap (op (2 : ℤ)) * (1 : S)) ⊗ₜ[R,scalarMap] u = 0
  rw [show scalarMap (op (2 : ℤ)) = 0 by decide, zero_mul, TensorProduct.zero_tmul]

private theorem extended_d_zero : K.d (-1) 0 = 0 := by
  have hd := Q.cochainComplex_d (-1) 0 1 0 (by decide) (by decide)
  rw [ModuleCat.RegularElement.projectiveResolution_d_one_zero] at hd
  change E.map (P.d (-1) 0) = 0
  rw [hd, Functor.map_comp, Functor.map_comp, extended_regular_d_zero,
    Limits.comp_zero, Limits.zero_comp]

private theorem extended_higher_term_zero : IsZero (K.X (-2)) := by
  have hz := ModuleCat.RegularElement.projectiveResolution_isZero_above.{0, 0}
    ℤ 2 twoRegular 2 (by decide)
  have hP : IsZero (P.X (-2)) := IsZero.of_iso hz (Q.cochainComplexXIso (-2) 2 (by decide))
  exact E.map_isZero hP

private theorem extended_incoming_d_zero : K.d (-2) (-1) = 0 :=
  extended_higher_term_zero.eq_of_src _ _

private def extendedTermIso : K.X (-1) ≅ 𝟙_ CS :=
  E.mapIso (Q.cochainComplexXIso (-1) 1 (by decide)) ≪≫
    E.mapIso (ModuleCat.DerivedTensor.Principal.regularTensorUnitIso ℤ) ≪≫
      ModuleCat.DerivedTensor.BaseChange.extensionModuleUnitIso scalarMap

private def extendedHomologyIso : K.homology (-1) ≅ 𝟙_ CS :=
  (K.isoHomologyπ (-2) (-1) (by rfl) extended_incoming_d_zero).symm ≪≫
    K.iCyclesIso (-1) 0 (by rfl) extended_d_zero ≪≫ extendedTermIso

private def xi : K.homology (-1) := extendedHomologyIso.inv.hom (op (1 : ZMod 2))

private theorem xi_ne_zero : xi ≠ 0 := by
  intro h
  have hh := congrArg extendedHomologyIso.hom.hom h
  rw [ModuleCat.hom_inv_apply, map_zero] at hh
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg MulOpposite.unop hh)

private def ordinaryExtendedAugmentation : K ⟶
    (CochainComplex.singleFunctor CS 0).obj (E.obj Y) :=
  (ModuleCat.DerivedTensor.BaseChange.extension scalarMap).map Q.π' ≫
    (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℤ) 0).hom.app Y

private theorem ordinaryExtendedAugmentation_not_quasiIso :
    ¬ QuasiIso ordinaryExtendedAugmentation := by
  intro h
  letI : QuasiIso ordinaryExtendedAugmentation := h
  have ht : IsZero (((CochainComplex.singleFunctor CS 0).obj (E.obj Y)).homology (-1)) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 (E.obj Y) (-1)
      (by decide)
  have hs : IsZero (K.homology (-1)) := IsZero.of_iso ht
    (asIso (HomologicalComplex.homologyMap ordinaryExtendedAugmentation (-1)))
  have hid : (𝟙 (K.homology (-1)) : K.homology (-1) ⟶ K.homology (-1)) = 0 :=
    hs.eq_of_src _ _
  exact xi_ne_zero (ConcreteCategory.congr_hom hid xi)

example : ¬ Module.Flat R scalarModule := scalarModule_not_flat

example (i : ℤ) : Projective (K.X i) :=
  ModuleCat.DerivedTensor.BaseChange.extended_term_projective scalarMap P i

example : K.IsStrictlyLE 0 :=
  ModuleCat.DerivedTensor.BaseChange.extended_isStrictlyLE scalarMap P 0

example : ModuleCat.DerivedTensor.IsKFlat K :=
  ModuleCat.DerivedTensor.BaseChange.extended_uniform_isKFlat scalarMap P 0

example : xi ≠ 0 ∧ extendedHomologyIso.hom.hom xi = op (1 : ZMod 2) :=
  ⟨xi_ne_zero, ModuleCat.hom_inv_apply extendedHomologyIso _⟩

example : ¬ QuasiIso ordinaryExtendedAugmentation := ordinaryExtendedAugmentation_not_quasiIso

section Derived

variable [HasDerivedCategory CR] [HasDerivedCategory CS]

example : ModuleCat.DerivedTensor.BaseChange.baseChangedTensor scalarMap P 0 ⋙
    ModuleCat.DerivedTensor.BaseChange.derivedRestriction scalarMap ≅
  ModuleCat.DerivedTensor.BaseChange.derivedRestriction scalarMap ⋙
    ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor P 0 :=
  ModuleCat.DerivedTensor.BaseChange.derivedProjectionFormula scalarMap P 0

example : (ModuleCat.DerivedTensor.BaseChange.derivedRestriction scalarMap).obj
    (DerivedCategory.Q.obj K) ≅
  (ModuleCat.DerivedTensor.boundedProjectiveLocalizedTensor P 0).obj
    (DerivedCategory.Q.obj ((ModuleCat.DerivedTensor.BaseChange.restriction scalarMap).obj
      (𝟙_ (ModuleCat.DerivedTensor.Complex S)))) :=
  ModuleCat.DerivedTensor.BaseChange.extendedProjectiveDerivedUnitIso scalarMap P 0

end Derived

end MathlibExtTest.DerivedTensor.BaseChange.NonflatIntegral
