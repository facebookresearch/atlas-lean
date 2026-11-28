/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.ExtCoefficientMaps
import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.CoefficientMaps
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Noncommutative coefficient precomposition in Hom and Ext

The regular two-by-two integer-matrix bimodule includes as the second factor of a product.
Projection back to that factor splits this nonidentity coefficient map. Both Hom
precomposition and its derived Ext transformation retain the contravariant composition order.
A nonzero degree-zero Ext class is constructed from the native Hom comparison, rather than
assumed as a premise. The inclusion/projection maps carry it through two different coefficient
objects and return it unchanged.
-/

noncomputable section

open CategoryTheory MulOpposite

namespace MathlibExtTest.BimoduleExtCoefficients

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private abbrev MR : ModuleCat Mᵐᵒᵖ := ModuleCat.of Mᵐᵒᵖ M

private instance : SMulCommClass M Mᵐᵒᵖ M where
  smul_comm a b x := (mul_assoc a x b.unop).symm

private instance : SMulCommClass M Mᵐᵒᵖ (M × M) where
  smul_comm a b x := Prod.ext (mul_assoc a x.1 b.unop).symm
    (mul_assoc a x.2 b.unop).symm

private def incl : M →ₗ[Mᵐᵒᵖ] M × M := LinearMap.inr Mᵐᵒᵖ M M
private def proj : M × M →ₗ[Mᵐᵒᵖ] M := LinearMap.snd Mᵐᵒᵖ M M

private lemma incl_left (r x : M) : incl (r • x) = r • incl x := by
  change (0, r * x) = (r * 0, r * x)
  rw [mul_zero]

private lemma proj_left (r : M) (x : M × M) : proj (r • x) = r • proj x := rfl

private lemma proj_incl : proj.comp incl = (LinearMap.id : M →ₗ[Mᵐᵒᵖ] M) := by
  apply LinearMap.ext
  intro x
  rfl

private def unit (i j : Fin 2) : M := fun a b => if a = i ∧ b = j then 1 else 0
private abbrev e01 := unit 0 1
private abbrev e10 := unit 1 0
private abbrev e00 := unit 0 0

private lemma e01_mul_e10 : e01 * e10 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unit, Matrix.mul_apply, Fin.sum_univ_two]

private def leftMul (a : M) : M →ₗ[Mᵐᵒᵖ] M where
  toFun x := a * x
  map_add' x y := mul_add a x y
  map_smul' r x := (mul_assoc a x r.unop).symm

private abbrev H := ModuleCat.BalancedTensorRight.homObj M M M MR
private abbrev H2 := ModuleCat.BalancedTensorRight.homObj M M (M × M) MR
private def idH : H := LinearMap.id
private def second : H2 := proj

private def homIncl : H2 ⟶ H :=
  ModuleCat.BalancedTensorRight.homCoefficientMap M M M (M × M) incl incl_left MR

example : incl e10 = (0, e10) ∧ incl e10 ≠ (e10, 0) := by
  constructor
  · rfl
  · intro h
    have hv := congrArg (fun x : M × M => x.2 1 0) h
    norm_num [incl, unit] at hv

example : (homIncl.hom second) e10 = e10 := by
  exact ModuleCat.BalancedTensorRight.homCoefficientMap_apply M M M (M × M)
    incl incl_left MR second e10

example : homIncl ≠ 0 := by
  intro h
  have hval := congrArg (fun f : H2 ⟶ H => (f.hom second) e10) h
  have he : (homIncl.hom second) e10 = e10 :=
    ModuleCat.BalancedTensorRight.homCoefficientMap_apply M M M (M × M)
      incl incl_left MR second e10
  have hz : e10 = 0 := he.symm.trans hval
  have hv := congrArg (fun x : M => x 1 0) hz
  norm_num [unit] at hv

example :
    ((ModuleCat.BalancedTensorRight.homMap M M (M × M)
      (ModuleCat.ofHom (leftMul e01)) ≫ homIncl).hom second) e10 = e00 ∧
    ((homIncl ≫ ModuleCat.BalancedTensorRight.homMap M M M
      (ModuleCat.ofHom (leftMul e01))).hom second) e10 = e00 := by
  have hv :
      ((homIncl ≫ ModuleCat.BalancedTensorRight.homMap M M M
        (ModuleCat.ofHom (leftMul e01))).hom second) e10 = e00 := by
    change e01 * (homIncl.hom second e10) = e00
    exact (congrArg (fun x : M => e01 * x)
      (ModuleCat.BalancedTensorRight.homCoefficientMap_apply M M M (M × M)
        incl incl_left MR second e10)).trans e01_mul_e10
  have hn := ModuleCat.BalancedTensorRight.homCoefficientMap_naturality M M M (M × M)
    incl incl_left (ModuleCat.ofHom (leftMul e01))
  constructor
  · exact (congrArg (fun f : H2 ⟶ H => (f.hom second) e10) hn).trans hv
  · exact hv

private abbrev E := (ModuleCat.BalancedTensorRight.extFunctor M M M 0).obj MR
private abbrev E2 := (ModuleCat.BalancedTensorRight.extFunctor M M (M × M) 0).obj MR
private def comparison : E ≅ H := (ModuleCat.BalancedTensorRight.extZeroIso M M M).app MR
private def xi : E := comparison.inv.hom idH

private lemma comparison_xi : comparison.hom.hom xi = idH :=
  congrArg (fun f : H ⟶ H => f.hom idH) comparison.inv_hom_id

private lemma xi_ne_zero : xi ≠ 0 := by
  intro h
  have he := (congrArg comparison.hom.hom h).trans comparison.hom.hom.map_zero
  have hz : idH = 0 := comparison_xi.symm.trans he
  have hv := congrArg (fun f : H => f e01) hz
  change e01 = (0 : M) at hv
  have hcoord := congrArg (fun x : M => x 0 1) hv
  norm_num [unit] at hcoord

private def extIncl : E2 ⟶ E :=
  ModuleCat.BalancedTensorRight.extCoefficientMap M M M (M × M) incl incl_left 0 MR
private def extProj : E ⟶ E2 :=
  ModuleCat.BalancedTensorRight.extCoefficientMap M M (M × M) M proj proj_left 0 MR

private lemma ext_return : extProj ≫ extIncl = 𝟙 E := by
  have hc := ModuleCat.BalancedTensorRight.extCoefficientTransformation_comp
    M M M (M × M) incl incl_left M proj proj_left 0
  have he := congrArg (fun a : ModuleCat.BalancedTensorRight.extFunctor M M M 0 ⟶
      ModuleCat.BalancedTensorRight.extFunctor M M M 0 => a.app MR) hc
  simpa only [extProj, extIncl, ModuleCat.BalancedTensorRight.extCoefficientMap, proj_incl,
    ModuleCat.BalancedTensorRight.extCoefficientTransformation_id, NatTrans.id_app] using! he

private def liftedClass : E2 := extProj.hom xi

example : xi ≠ 0 := xi_ne_zero

example : extIncl.hom liftedClass = xi := by
  have h := congrArg (fun f : E ⟶ E => f.hom xi) ext_return
  exact h

example : liftedClass ≠ 0 := by
  intro h
  have hr : extIncl.hom liftedClass = xi :=
    congrArg (fun f : E ⟶ E => f.hom xi) ext_return
  have hz := (congrArg extIncl.hom h).trans extIncl.hom.map_zero
  exact xi_ne_zero (hr.symm.trans hz)

example : comparison.hom.hom (extIncl.hom liftedClass) = idH := by
  have hr : extIncl.hom liftedClass = xi :=
    congrArg (fun f : E ⟶ E => f.hom xi) ext_return
  exact (congrArg comparison.hom.hom hr).trans comparison_xi

private def inclR : M →ₗ[M] M × M := LinearMap.inr M M M

private lemma inclR_right (r : Mᵐᵒᵖ) (x : M) : inclR (r • x) = r • inclR x := by
  change (0, x * r.unop) = (0 * r.unop, x * r.unop)
  rw [zero_mul]

private lemma counit_pure (B : Type) [AddCommGroup B] [Module M B] [Module Mᵐᵒᵖ B]
    [SMulCommClass M Mᵐᵒᵖ B]
    (h : ModuleCat.BalancedTensorRight.homObj M M B MR) (b : B) :
    ((ModuleCat.BalancedTensorRight.tensorAdjunction M M B).counit.app MR).hom
      (TensorProduct.Balanced.mk ℤ M (ModuleCat.BalancedTensorRight.homObj M M B MR) B h b) =
        h b := by
  let A := ModuleCat.BalancedTensorRight.homObj M M B MR
  let e := ModuleCat.BalancedTensorRight.tensorHomEquiv M M B A MR
  have he : e.symm (𝟙 A) =
      (ModuleCat.BalancedTensorRight.tensorAdjunction M M B).counit.app MR := by
    simpa only [e, A, ModuleCat.BalancedTensorRight.tensorAdjunction,
      ModuleCat.BalancedTensorRight.tensorFunctor, Adjunction.mkOfHomEquiv_homEquiv] using!
      (ModuleCat.BalancedTensorRight.tensorAdjunction M M B).homEquiv_symm_id MR
  have hv := ModuleCat.BalancedTensorRight.tensorHomEquiv_symm_mk M M B A MR (𝟙 A) h b
  have hc := congrArg (fun f : ModuleCat.BalancedTensorRight.tensorObj M M B A ⟶ MR =>
    f.hom (TensorProduct.Balanced.mk ℤ M A B h b)) he
  exact hc.symm.trans hv

private def tensorIncl := ModuleCat.BalancedTensorRight.tensorCoefficientTransformation
  M M M (M × M) inclR inclR_right
private def mate := conjugateEquiv
  (ModuleCat.BalancedTensorRight.tensorAdjunction M M (M × M))
  (ModuleCat.BalancedTensorRight.tensorAdjunction M M M) tensorIncl

-- The native mate sends a second-coordinate functional to its precomposition by the inclusion.
example : ((mate.app MR).hom second) e10 = e10 := by
  have hn := conjugateEquiv_counit
    (ModuleCat.BalancedTensorRight.tensorAdjunction M M (M × M))
    (ModuleCat.BalancedTensorRight.tensorAdjunction M M M) tensorIncl MR
  have hv := congrArg (fun f : ModuleCat.BalancedTensorRight.tensorObj M M M H2 ⟶ MR =>
    f.hom (TensorProduct.Balanced.mk ℤ M H2 M second e10)) hn
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.BalancedTensorRight.tensorMap_mk, tensorIncl,
    ModuleCat.BalancedTensorRight.tensorCoefficientTransformation_app,
    ModuleCat.BalancedTensorRight.tensorCoefficientMap_mk, counit_pure,
    second, inclR, proj] using! hv

end MathlibExtTest.BimoduleExtCoefficients
