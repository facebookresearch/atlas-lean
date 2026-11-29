/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtNaturality
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# A noncentral regular matrix and its first Ext class

Let R=M₂(ℤ) and a=diag(2,1). Left multiplication by a is injective,
although a is not central. Take the regular right coefficient M=R.
Right multiplication by a doubles its first column and retains its
second column.

The Yoneda class represented by E₁₀ is nonzero in Ext¹_right-R(R/aR,R).
The additive cokernel comparison sends it to the class of E₁₀, detected
by its (1,0) entry modulo two. The opposite multiplication order has
(1,0) coordinate one instead of two, so it cannot give this cokernel.

The independent-world factory is also instantiated with coefficient
carrier universe one and common carrier universe two.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian Limits ModuleCat.RegularElement

namespace MathlibExtTest.RegularElementExt

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ

private def diagonalEntries (i : Fin 2) : ℤ := if i = 0 then 2 else 1
private def a : R := Matrix.diagonal diagonalEntries
private def e10 : R := Matrix.single 1 0 (1 : ℤ)
private def m10 : M := MulOpposite.op e10

private lemma a_left_regular : IsLeftRegular a := by
  intro X Y h
  ext i j
  have hij := congrArg (fun B : R => B i j) h
  change (Matrix.diagonal diagonalEntries * X) i j =
    (Matrix.diagonal diagonalEntries * Y) i j at hij
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul] at hij
  by_cases hi : i = 0
  · simp only [diagonalEntries, if_pos hi] at hij
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hij
  · simp only [diagonalEntries, if_neg hi, one_mul] at hij
    exact hij

private lemma a_e10_coordinate : (a * e10) 1 0 = 1 := by
  change ((Matrix.diagonal diagonalEntries * Matrix.single (1 : Fin 2) (0 : Fin 2)
    (1 : ℤ) : R) (1 : Fin 2) (0 : Fin 2)) = 1
  rw [Matrix.diagonal_mul]
  norm_num [diagonalEntries, Matrix.single]

private lemma e10_a_coordinate : (e10 * a) 1 0 = 2 := by
  change ((Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) *
    Matrix.diagonal diagonalEntries : R) (1 : Fin 2) (0 : Fin 2)) = 2
  rw [Matrix.mul_diagonal]
  norm_num [diagonalEntries, Matrix.single]

private lemma a_not_central_probe : a * e10 ≠ e10 * a := by
  intro h
  have hij := congrArg (fun B : R => B 1 0) h
  rw [a_e10_coordinate, e10_a_coordinate] at hij
  norm_num at hij

private def detectorAdd : M →+ ZMod 2 where
  toFun m := (m.unop (1 : Fin 2) 0 : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    change ((x.unop (1 : Fin 2) 0 + y.unop 1 0 : ℤ) : ZMod 2) =
      (x.unop 1 0 : ZMod 2) + (y.unop 1 0 : ZMod 2)
    exact Int.cast_add _ _

private lemma detectorAdd_m10 : detectorAdd m10 = 1 := by
  change ((Matrix.single (1 : Fin 2) 0 (1 : ℤ)) 1 0 : ZMod 2) = 1
  norm_num [Matrix.single]

private lemma detectorAdd_action :
    AddCommGrpCat.ofHom (coefficientRightAction R a M) ≫
      AddCommGrpCat.ofHom detectorAdd = 0 := by
  apply AddCommGrpCat.ext
  intro m
  let m' : Rᵐᵒᵖ := m
  change ((m'.unop * Matrix.diagonal diagonalEntries) (1 : Fin 2) 0 : ZMod 2) = 0
  rw [Matrix.mul_diagonal]
  change ((m'.unop (1 : Fin 2) 0 * 2 : ℤ) : ZMod 2) = 0
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  exact (Int.cast_mul (m'.unop (1 : Fin 2) 0) 2).trans
    ((congrArg (fun z : ZMod 2 => (m'.unop (1 : Fin 2) 0 : ZMod 2) * z) htwo).trans
      (mul_zero _))

private def cokernelDetector : coefficientRightCokernel R a M ⟶ AddCommGrpCat.of (ZMod 2) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction R a M))
    (AddCommGrpCat.ofHom detectorAdd) detectorAdd_action

private def ξ : Ext.{0} (quotient.{0, 0} R a) M 1 :=
  quotientExtOneClass.{0, 0} R M a a_left_regular m10

private lemma ξ_coordinate :
    cokernelDetector.hom ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom ξ) = 1 := by
  change cokernelDetector.hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (quotientExtOneClass.{0, 0} R M a a_left_regular m10)) = 1
  rw [quotientExtOneIso_class]
  have h := ConcreteCategory.congr_hom
    (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction R a M))
      (AddCommGrpCat.ofHom detectorAdd) detectorAdd_action) m10
  exact h.trans detectorAdd_m10

example : IsLeftRegular a := a_left_regular

example : a * e10 ≠ e10 * a := a_not_central_probe

example : (coefficientRightAction R a M m10).unop (1 : Fin 2) 0 = 2 :=
  e10_a_coordinate

example :
    cokernelDetector.hom ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom ξ) = 1 :=
  ξ_coordinate

example : ξ ≠ 0 := by
  intro h
  have hv := ξ_coordinate
  rw [h, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

example :
    let M1 : ModuleCat.{1} Rᵐᵒᵖ := (ModuleCat.uliftFunctor.{1, 0} Rᵐᵒᵖ).obj M
    let M2 : ModuleCat.{2} Rᵐᵒᵖ := (ModuleCat.uliftFunctor.{2, 1} Rᵐᵒᵖ).obj M1
    Nonempty
      (AddCommGrpCat.of (Ext.{2} (quotient.{0, 2} R a) M2 1) ≅
        coefficientRightCokernel R a M2) := by
  dsimp only
  exact ⟨quotientExtOneIsoAt.{0, 1, 2} R a a_left_regular
    ((ModuleCat.uliftFunctor.{1, 0} Rᵐᵒᵖ).obj M)⟩

/-! Left coefficient multiplication, direct sums and Ext naturality. -/

private def regularCoefficientIso : rightRegular.{0, 0} R ≅ M :=
  (ULift.moduleEquiv : ULift Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ).toModuleIso

private def coefficientLeft (b : R) : M ⟶ M :=
  regularCoefficientIso.inv ≫ leftMultiplication.{0, 0} R b ≫ regularCoefficientIso.hom

private lemma coefficientLeft_unop (b : R) (m : M) :
    ((coefficientLeft b).hom m).unop = b * m.unop := rfl

private def e01 : R := Matrix.single 0 1 (1 : ℤ)
private def firstMap : M ⟶ M := coefficientLeft e01
private def secondMap : M ⟶ M := coefficientLeft e10
private def doubleMap : M ⟶ M := 𝟙 M + 𝟙 M
private def tripleMap : M ⟶ M := 𝟙 M + doubleMap

private def rowDetectorAdd (i : Fin 2) : M →+ ZMod 2 where
  toFun m := (m.unop i 0 : ZMod 2)
  map_zero' := rfl
  map_add' x y := Int.cast_add _ _

private lemma rowDetector_action (i : Fin 2) :
    AddCommGrpCat.ofHom (coefficientRightAction R a M) ≫
      AddCommGrpCat.ofHom (rowDetectorAdd i) = 0 := by
  apply AddCommGrpCat.ext
  intro m
  let m' : Rᵐᵒᵖ := m
  change ((m'.unop * Matrix.diagonal diagonalEntries) i 0 : ZMod 2) = 0
  rw [Matrix.mul_diagonal]
  change ((m'.unop i 0 * 2 : ℤ) : ZMod 2) = 0
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := by decide
  exact (Int.cast_mul (m'.unop i 0) 2).trans
    ((congrArg (fun z : ZMod 2 => (m'.unop i 0 : ZMod 2) * z) htwo).trans (mul_zero _))

private def rowDetector (i : Fin 2) :
    coefficientRightCokernel R a M ⟶ AddCommGrpCat.of (ZMod 2) :=
  cokernel.desc (AddCommGrpCat.ofHom (coefficientRightAction R a M))
    (AddCommGrpCat.ofHom (rowDetectorAdd i)) (rowDetector_action i)

private lemma transported_coordinate (g : M ⟶ M) (i : Fin 2) :
    (rowDetector i).hom
      ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
        (((extFunctorObj (quotient.{0, 0} R a) 1).map g).hom ξ)) =
      rowDetectorAdd i (g.hom m10) := by
  let F : ModuleCat.{0} Rᵐᵒᵖ ⥤ AddCommGrpCat.{0} :=
    extFunctorObj (quotient.{0, 0} R a) 1
  let π := cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))
  have hn : F.map g ≫ (quotientExtOneIso.{0, 0} R M a a_left_regular).hom =
      (quotientExtOneIso.{0, 0} R M a a_left_regular).hom ≫
        coefficientRightCokernelMap R a g :=
    quotientExtOneIso_naturality.{0, 0} R a a_left_regular g
  have h :
      (quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
          (((extFunctorObj (quotient.{0, 0} R a) 1).map g).hom ξ) =
        (coefficientRightCokernelMap R a g).hom
          ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom ξ) :=
    congrArg (fun f : F.obj M ⟶ coefficientRightCokernel R a M => f.hom (ξ : F.obj M)) hn
  have hx : (quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom ξ = π.hom m10 :=
    quotientExtOneIso_class R M a a_left_regular m10
  have hp : (coefficientRightCokernelMap R a g).hom (π.hom m10) = π.hom (g.hom m10) :=
    ConcreteCategory.congr_hom (coefficientRightCokernelMap_π R a g) m10
  have hd : (rowDetector i).hom (π.hom (g.hom m10)) = rowDetectorAdd i (g.hom m10) :=
    ConcreteCategory.congr_hom
      (cokernel.π_desc (AddCommGrpCat.ofHom (coefficientRightAction R a M))
        (AddCommGrpCat.ofHom (rowDetectorAdd i)) (rowDetector_action i)) (g.hom m10)
  exact (congrArg (rowDetector i).hom (h.trans
    (congrArg (coefficientRightCokernelMap R a g).hom hx))).trans
      ((congrArg (rowDetector i).hom hp).trans hd)

example : (rowDetector 0).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map firstMap).hom ξ)) = 1 := by
  rw [transported_coordinate]
  change (((e01 * e10) 0 0 : ℤ) : ZMod 2) = 1
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] <;> decide

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map firstMap).hom ξ)) = 0 := by
  rw [transported_coordinate]
  change (((e01 * e10) 1 0 : ℤ) : ZMod 2) = 0
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] <;> decide

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map doubleMap).hom ξ)) = 0 := by
  rw [transported_coordinate]
  change (((e10 + e10) 1 0 : ℤ) : ZMod 2) = 0
  norm_num [e10, Matrix.single_apply] <;> decide

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map tripleMap).hom ξ)) = 1 := by
  rw [transported_coordinate]
  change (((e10 + (e10 + e10)) 1 0 : ℤ) : ZMod 2) = 1
  norm_num [e10, Matrix.single_apply] <;> decide

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map (firstMap ≫ secondMap)).hom ξ)) = 1 := by
  rw [transported_coordinate]
  change (((e10 * (e01 * e10)) 1 0 : ℤ) : ZMod 2) = 1
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] <;> decide

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map (secondMap ≫ firstMap)).hom ξ)) = 0 := by
  rw [transported_coordinate]
  change (((e01 * (e10 * e10)) 1 0 : ℤ) : ZMod 2) = 0
  norm_num [e01, e10, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] <;> decide

private abbrev MM : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ (M × M)

private def pairCoefficient : M ⟶ MM :=
  ModuleCat.ofHom ((firstMap.hom).prod (LinearMap.id : M →ₗ[Rᵐᵒᵖ] M))

private def firstCoefficient : MM ⟶ M := ModuleCat.ofHom (LinearMap.fst Rᵐᵒᵖ M M)
private def secondCoefficient : MM ⟶ M := ModuleCat.ofHom (LinearMap.snd Rᵐᵒᵖ M M)

private lemma pair_first : pairCoefficient ≫ firstCoefficient = firstMap :=
  ModuleCat.hom_ext rfl

private lemma pair_second : pairCoefficient ≫ secondCoefficient = 𝟙 M :=
  ModuleCat.hom_ext rfl

private def pairClass : Ext.{0} (quotient.{0, 0} R a) MM 1 :=
  ((extFunctorObj (quotient.{0, 0} R a) 1).map pairCoefficient).hom ξ

example : (quotientExtOneIso.{0, 0} R MM a a_left_regular).hom.hom pairClass =
    (coefficientRightCokernelMap R a pairCoefficient).hom
      ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom ξ) := by
  let F : ModuleCat.{0} Rᵐᵒᵖ ⥤ AddCommGrpCat.{0} :=
    extFunctorObj (quotient.{0, 0} R a) 1
  have hn : F.map pairCoefficient ≫ (quotientExtOneIso.{0, 0} R MM a a_left_regular).hom =
      (quotientExtOneIso.{0, 0} R M a a_left_regular).hom ≫
        coefficientRightCokernelMap R a pairCoefficient :=
    quotientExtOneIso_naturality.{0, 0} R a a_left_regular pairCoefficient
  exact congrArg
    (fun f : F.obj M ⟶ coefficientRightCokernel R a MM => f.hom (ξ : F.obj M)) hn

example : (quotientExtOneIso.{0, 0} R MM a a_left_regular).inv.hom
    ((coefficientRightCokernelMap R a pairCoefficient).hom
      ((cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))).hom m10)) =
      pairClass := by
  let F : ModuleCat.{0} Rᵐᵒᵖ ⥤ AddCommGrpCat.{0} :=
    extFunctorObj (quotient.{0, 0} R a) 1
  let π := cokernel.π (AddCommGrpCat.ofHom (coefficientRightAction R a M))
  have hn : coefficientRightCokernelMap R a pairCoefficient ≫
      (quotientExtOneIso.{0, 0} R MM a a_left_regular).inv =
    (quotientExtOneIso.{0, 0} R M a a_left_regular).inv ≫ F.map pairCoefficient :=
    (quotientExtOneFunctorIso.{0, 0} R a a_left_regular).inv.naturality pairCoefficient
  have h : (quotientExtOneIso.{0, 0} R MM a a_left_regular).inv.hom
      ((coefficientRightCokernelMap R a pairCoefficient).hom (π.hom m10)) =
    (F.map pairCoefficient).hom
      ((quotientExtOneIso.{0, 0} R M a a_left_regular).inv.hom (π.hom m10)) :=
    congrArg (fun f : coefficientRightCokernel R a M ⟶ F.obj MM => f.hom (π.hom m10)) hn
  have hx := quotientExtOneIso_inv_mk.{0, 0} R M a a_left_regular m10
  exact h.trans (congrArg (F.map pairCoefficient).hom hx)

private lemma pair_return :
    ((extFunctorObj (quotient.{0, 0} R a) 1).map secondCoefficient).hom pairClass = ξ := by
  let F : ModuleCat.{0} Rᵐᵒᵖ ⥤ AddCommGrpCat.{0} :=
    extFunctorObj (quotient.{0, 0} R a) 1
  have hm : F.map (pairCoefficient ≫ secondCoefficient) = 𝟙 (F.obj M) :=
    (congrArg (fun g : M ⟶ M => F.map g) pair_second).trans (F.map_id M)
  have hp : F.map pairCoefficient ≫ F.map secondCoefficient = 𝟙 (F.obj M) :=
    (F.map_comp pairCoefficient secondCoefficient).symm.trans hm
  exact congrArg (fun f : F.obj M ⟶ F.obj M => f.hom (ξ : F.obj M)) hp

example : pairClass ≠ 0 := by
  intro h
  have hz : ξ = 0 := pair_return.symm.trans
    ((congrArg ((extFunctorObj (quotient.{0, 0} R a) 1).map secondCoefficient).hom h).trans
      (map_zero _))
  have hv := ξ_coordinate
  rw [hz, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

example : (rowDetector 1).hom
    ((quotientExtOneIso.{0, 0} R M a a_left_regular).hom.hom
      (((extFunctorObj (quotient.{0, 0} R a) 1).map secondCoefficient).hom pairClass)) = 1 := by
  rw [pair_return]
  exact ξ_coordinate

example : HasProjectiveDimensionLE (quotient.{0, 0} R a) 1 :=
  quotient_hasProjectiveDimensionLE_one.{0, 0} R a a_left_regular

example : ∀ e : Ext.{0} (quotient.{0, 0} R a) MM 2, e = 0 := by
  letI := quotient_hasProjectiveDimensionLE_one.{0, 0} R a a_left_regular
  intro e
  exact e.eq_zero_of_hasProjectiveDimensionLT 2 (by decide)

example : ¬ HasProjectiveDimensionLT (quotient.{0, 0} R a) 1 := by
  intro h
  letI := h
  have hz := ξ.eq_zero_of_hasProjectiveDimensionLT 1 (by decide)
  have hv := ξ_coordinate
  rw [hz, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

end MathlibExtTest.RegularElementExt
