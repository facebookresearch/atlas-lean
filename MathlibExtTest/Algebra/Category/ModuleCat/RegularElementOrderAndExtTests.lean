/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Ordered regular-module maps and nonzero first Ext representatives

In the integer matrix ring, left multiplication by `diag(2,1)` sends the matrix
unit E01 to twice E01. The right coefficient action sends E01 to itself. The
same left-regular element gives both the finite resolution and the separate
projective presentation resolution.

For the integer quotient by `2`, the Yoneda representative `1` has nonzero first
Ext, detected modulo `2`. The comparison is exercised both before and after a
universe-one coefficient lift. Raw quotient and action maps are also exercised
at `0`, where no left-regular resolution or first-Ext presentation is asserted.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open ModuleCat.RegularElement
open scoped ZeroObject

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.RegularElementOrderAndExt

namespace MatrixOrder

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private def a : R := Matrix.diagonal (fun i => if i = 0 then 2 else 1)
private def b : R := Matrix.single 0 1 (1 : ℤ)
private abbrev U := rightRegular.{0, 0} R
private def point : U := ULift.up (MulOpposite.op b)

private theorem regular : IsLeftRegular a := by
  intro x y h
  ext i j
  have hx : (a * x) i j = (if i = 0 then 2 else 1) * x i j :=
    Matrix.diagonal_mul (fun i => if i = 0 then 2 else 1) x i j
  have hy : (a * y) i j = (if i = 0 then 2 else 1) * y i j :=
    Matrix.diagonal_mul (fun i => if i = 0 then 2 else 1) y i j
  have hv := hx.symm.trans ((congrArg (fun m : R => m i j) h).trans hy)
  by_cases hi : i = 0
  · rw [if_pos hi] at hv
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hv
  · rw [if_neg hi] at hv
    exact (one_mul (x i j)).symm.trans (hv.trans (one_mul (y i j)))

private lemma left_coordinate :
    (((leftMultiplication.{0, 0} R a).hom point).down.unop) 0 1 = 2 :=
  (congrArg (fun m : R => m 0 1) (leftMultiplication_unop_apply.{0, 0} R a point)).trans
    (by norm_num [a, b, point, Matrix.mul_apply, Fin.sum_univ_two])

private lemma right_coordinate :
    ((coefficientRightAction R a U point).down.unop) 0 1 = 1 := by
  change (b * a) 0 1 = 1
  norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_two]

private abbrev finite := finiteResolution.{0, 0} R a regular
private abbrev projective := projectiveResolution.{0, 0} R a regular

example : a * b ≠ b * a := by
  intro h
  have hv := congrArg (fun m : R => m 0 1) h
  have hl : (a * b) 0 1 = (2 : ℤ) := by
    norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (b * a) 0 1 = (1 : ℤ) := by
    norm_num [a, b, Matrix.mul_apply, Fin.sum_univ_two]
  exact (by decide : (2 : ℤ) ≠ 1) (hl.symm.trans (hv.trans hr))

example :
    (((leftMultiplication.{0, 0} R a).hom point).down.unop) 0 1 = 2 ∧
      ((coefficientRightAction R a U point).down.unop) 0 1 = 1 :=
  ⟨left_coordinate, right_coordinate⟩

example : finite.bound = 1 := finiteResolution_bound.{0, 0} R a regular

example : finite.mappedComplex.X 0 = U := finiteResolution_X_zero.{0, 0} R a regular

example : finite.mappedComplex.X 1 = U := finiteResolution_X_one.{0, 0} R a regular

example : Projective (projective.complex.X 0) := projective.projective 0

example : Projective (projective.complex.X 1) := projective.projective 1

example : projective.complex.d 1 0 = leftMultiplication.{0, 0} R a :=
  projectiveResolution_d_one_zero.{0, 0} R a regular

example : IsZero (projective.complex.X 2) :=
  projectiveResolution_isZero_above.{0, 0} R a regular 2 (by decide)

end MatrixOrder

namespace IntegerExt

private abbrev M₀ := rightRegular.{0, 0} ℤ
private abbrev liftCoefficients := ModuleCat.uliftFunctor.{1, 0} ℤᵐᵒᵖ
private abbrev M₁ := liftCoefficients.obj M₀
private instance : Module ℤᵐᵒᵖ M₀ := M₀.isModule
private instance : Module ℤᵐᵒᵖ M₁ := M₁.isModule
private def one₀ : M₀ := ULift.up (MulOpposite.op (1 : ℤ))
private def one₁ : M₁ := ULift.up one₀

private theorem regular_two : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def reduce₀ : M₀ →+ ZMod 2 where
  toFun m := (m.down.unop : ZMod 2)
  map_zero' := rfl
  map_add' x y := Int.cast_add x.down.unop y.down.unop

private def reduce₁ : M₁ →+ ULift.{1} (ZMod 2) where
  toFun m := ULift.up (m.down.down.unop : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    apply ULift.ext
    exact Int.cast_add x.down.down.unop y.down.down.unop

private lemma annihilates₀ : AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₀) ≫
    AddCommGrpCat.ofHom reduce₀ = 0 := by
  apply AddCommGrpCat.ext
  intro m
  change ((m.down.unop * 2 : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  exact mul_zero _

private lemma annihilates₁ : AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₁) ≫
    AddCommGrpCat.ofHom reduce₁ = 0 := by
  apply AddCommGrpCat.ext
  intro m
  apply ULift.ext
  change ((m.down.down.unop * 2 : ℤ) : ZMod 2) = 0
  rw [Int.cast_mul]
  exact mul_zero _

private def detector₀ : coefficientRightCokernel ℤ 2 M₀ ⟶ AddCommGrpCat.of (ZMod 2) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₀))
    (AddCommGrpCat.ofHom reduce₀) annihilates₀

private def detector₁ : coefficientRightCokernel ℤ 2 M₁ ⟶
    AddCommGrpCat.of (ULift.{1} (ZMod 2)) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₁))
    (AddCommGrpCat.ofHom reduce₁) annihilates₁

private def class₀ : Ext.{0} (quotient.{0, 0} ℤ 2) M₀ 1 :=
  quotientExtOneClass.{0, 0} ℤ M₀ 2 regular_two one₀
private def class₁ : Ext.{1} (quotient.{0, 1} ℤ 2) M₁ 1 :=
  quotientExtOneClass.{0, 1} ℤ M₁ 2 regular_two one₁
private def comparison₀ := quotientExtOneIso.{0, 0} ℤ M₀ 2 regular_two
private def comparison₁ := quotientExtOneIsoAt.{0, 0, 1} ℤ 2 regular_two M₀

private lemma detected₀ : detector₀.hom (comparison₀.hom.hom class₀) = 1 := by
  have h := quotientExtOneIso_class.{0, 0} ℤ M₀ 2 regular_two one₀
  have hp := ConcreteCategory.congr_hom
    (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₀))
      (AddCommGrpCat.ofHom reduce₀) annihilates₀) one₀
  exact (congrArg detector₀.hom h).trans hp

private lemma detected₁ : detector₁.hom (comparison₁.hom.hom class₁) = ULift.up (1 : ZMod 2) := by
  have h := quotientExtOneIso_class.{0, 1} ℤ M₁ 2 regular_two one₁
  have hp := ConcreteCategory.congr_hom
    (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₁))
      (AddCommGrpCat.ofHom reduce₁) annihilates₁) one₁
  exact (congrArg detector₁.hom h).trans hp

example : detector₀.hom (comparison₀.hom.hom class₀) = (1 : ZMod 2) := detected₀

example : class₀ ≠ 0 := by
  intro h
  have hz : detector₀.hom (comparison₀.hom.hom class₀) = 0 :=
    (congrArg (fun x => detector₀.hom (comparison₀.hom.hom x)) h).trans
      ((congrArg detector₀.hom comparison₀.hom.hom.map_zero).trans detector₀.hom.map_zero)
  exact one_ne_zero (detected₀.symm.trans hz)

example : detector₁.hom (comparison₁.hom.hom class₁) = ULift.up (1 : ZMod 2) := detected₁

example : class₁ ≠ 0 := by
  intro h
  have hz : detector₁.hom (comparison₁.hom.hom class₁) = 0 :=
    (congrArg (fun x => detector₁.hom (comparison₁.hom.hom x)) h).trans
      ((congrArg detector₁.hom comparison₁.hom.hom.map_zero).trans detector₁.hom.map_zero)
  exact one_ne_zero (congrArg ULift.down (detected₁.symm.trans hz))

example : comparison₀.inv.hom
    ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₀))).hom one₀) = class₀ :=
  quotientExtOneIso_inv_mk.{0, 0} ℤ M₀ 2 regular_two one₀

example : comparison₁.inv.hom
    ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction ℤ 2 M₁))).hom one₁) = class₁ :=
  quotientExtOneIso_inv_mk.{0, 1} ℤ M₁ 2 regular_two one₁

private lemma zero_differential : leftMultiplication.{0, 0} ℤ 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  apply ULift.ext
  change m.down * MulOpposite.op (0 : ℤ) = 0
  rw [MulOpposite.op_zero, mul_zero]

private lemma rawZeroCondition : leftMultiplication.{0, 0} ℤ 0 ≫ 𝟙 M₀ = 0 :=
  (congrArg (fun f : M₀ ⟶ M₀ => f ≫ 𝟙 M₀) zero_differential).trans zero_comp

private def rawZeroRetraction : quotient.{0, 0} ℤ 0 ⟶ M₀ :=
  cokernel.desc (leftMultiplication.{0, 0} ℤ 0) (𝟙 M₀) rawZeroCondition

example : (cokernel.π (leftMultiplication.{0, 0} ℤ 0)).hom one₀ ≠ 0 := by
  intro h
  have hp := ConcreteCategory.congr_hom
    (cokernel.π_desc (leftMultiplication.{0, 0} ℤ 0) (𝟙 M₀) rawZeroCondition) one₀
  have hz := (congrArg rawZeroRetraction.hom h).trans rawZeroRetraction.hom.map_zero
  have he : one₀ = 0 := hp.symm.trans hz
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg (fun m : M₀ => m.down.unop) he)

example : coefficientRightAction ℤ 0 M₁ = 0 := by
  apply AddMonoidHom.ext
  intro m
  exact zero_smul ℤᵐᵒᵖ m

example : coefficientAction ℤ 0 (ModuleCat.of ℤ ℤ) = 0 := by
  apply AddMonoidHom.ext
  intro m
  exact zero_smul ℤ m

end IntegerExt

end MathlibExtTest.RegularElementOrderAndExt
