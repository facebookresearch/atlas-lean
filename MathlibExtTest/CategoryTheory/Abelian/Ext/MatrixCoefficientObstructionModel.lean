/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedUniversal
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
# Matrix coefficient obstruction models

The source is the category of modules over two-by-two matrices over `Z/4`.
The target is the additive category of two-point diagrams after forgetting
the matrix action. The source Ext universe is zero and the target Ext
universe is one. Left multiplication by the upper projection, lower
projection and swap gives noncommuting natural coefficient maps.

All classes and additive readers below are constructed before any quotient
comparison. Source-linear maps commute with the coefficient actions. The
resulting commutator reader proves that the lower projection is a nonzero
ordinary quotient class. Evaluation at the opposite projection proves two
nonzero mixed quotient classes. The ring reduction to matrices over `Z/2`
is the actual native ring homomorphism, without a new scalar instance.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel

namespace ExtCoefficientMatrixModel

abbrev R₄ := Matrix (Fin 2) (Fin 2) (ZMod 4)
abbrev R₂ := Matrix (Fin 2) (Fin 2) (ZMod 2)
abbrev C₄ := ModuleCat.{0} R₄
abbrev C₂ := ModuleCat.{0} R₂
abbrev Base := AddCommGrpCat.{0}
abbrev I := Discrete (Fin 2)
abbrev D := I ⥤ Base
abbrev constant : Base ⥤ D := Functor.const I
abbrev F₄ : C₄ ⥤ D := forget₂ C₄ Base ⋙ constant
abbrev F₂ : C₂ ⥤ D := forget₂ C₂ Base ⋙ constant
abbrev X : C₄ := ModuleCat.of R₄ R₄
abbrev point : I := Discrete.mk 0

instance : constant.Additive where
  map_add {X Y f g} := by
    apply NatTrans.ext
    intro i
    rfl

instance : HasExt.{1} D := HasExt.standard _

def r : R₄ := !![1, 0; 0, 0]
def s : R₄ := !![0, 1; 1, 0]
def b : R₄ := s * r * s

def reductionRing : R₄ →+* R₂ :=
  (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).mapMatrix

theorem s_square : s * s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [s, Matrix.mul_apply, Fin.sum_univ_two]

theorem r_square : r * r = r := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [r, Matrix.mul_apply, Fin.sum_univ_two]

theorem b_square : b * b = b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two]

theorem r_b_zero : r * b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two]

theorem b_r_zero : b * r = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two]

theorem r_nonzero : r ≠ 0 := by
  intro h
  have hc := congrArg (fun a : R₄ => a 0 0) h
  norm_num [r] at hc

theorem b_nonzero : b ≠ 0 := by
  intro h
  have hc := congrArg (fun a : R₄ => a 1 1) h
  norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two] at hc

theorem b_s : b * s = s * r := by
  rw [b, mul_assoc, s_square, mul_one]

theorem s_b_s : s * b * s = r := by
  calc
    s * b * s = (s * s) * r * (s * s) := by simp only [b, mul_assoc]
    _ = r := by rw [s_square, one_mul, mul_one]

theorem b_s_noncommuting : b * s ≠ s * b := by
  intro h
  have hc := congrArg (fun a : R₄ => a 0 1) h
  norm_num [b, r, s, Matrix.mul_apply, Fin.sum_univ_two] at hc

theorem r_s_noncommuting : r * s ≠ s * r := by
  intro h
  have hc := congrArg (fun a : R₄ => a 0 1) h
  norm_num [r, s, Matrix.mul_apply, Fin.sum_univ_two] at hc

def coefficient₄ (a : R₄) : F₄ ⟶ F₄ :=
  whiskerRight ((ModuleCat.smulNatTrans R₄) a).asHom constant

def coefficient₂ (a : R₂) : F₂ ⟶ F₂ :=
  whiskerRight ((ModuleCat.smulNatTrans R₂) a).asHom constant

theorem coefficient₄_comp (a c : R₄) :
    coefficient₄ a ≫ coefficient₄ c = coefficient₄ (c * a) := by
  apply NatTrans.ext
  intro M
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  change c • (a • x) = (c * a) • x
  exact (mul_smul c a x).symm

theorem coefficient₄_one : coefficient₄ 1 = 𝟙 F₄ := by
  apply NatTrans.ext
  intro M
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  exact one_smul R₄ x

theorem coefficient₄_zero : coefficient₄ 0 = 0 := by
  apply NatTrans.ext
  intro M
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  exact zero_smul R₄ x

abbrev α := coefficient₄ r
abbrev τ := coefficient₄ s
abbrev σ := coefficient₄ s
abbrev β := coefficient₄ b

theorem actual_square : α ≫ τ = σ ≫ β := by
  rw [coefficient₄_comp, coefficient₄_comp, b_s]

theorem bad_square : α ≫ τ ≠ σ ≫ α := by
  intro h
  have hc := congrArg (fun η => ((η.app X).app point).hom (1 : R₄)) h
  change s * (r * 1) = r * (s * 1) at hc
  rw [mul_one, mul_one] at hc
  exact r_s_noncommuting hc.symm

theorem native_mk_read {A B : D} (f : A ⟶ B) :
    Ext.addEquiv₀ (Ext.mk₀ f : Ext.{1} A B 0) = f := by
  change Ext.addEquiv₀ (Ext.addEquiv₀.symm f) = f
  exact AddEquiv.apply_symm_apply _ _

def evalAt (a : R₄) : (F₄.obj X ⟶ F₄.obj X) →+ R₄ where
  toFun f := (f.app point).hom a
  map_zero' := rfl
  map_add' f g := rfl

def leftMul (a : R₄) : R₄ →+ R₄ where
  toFun x := a * x
  map_zero' := mul_zero a
  map_add' x y := mul_add a x y

def ordinaryRawReader : Ext.{1} (F₄.obj X) (F₄.obj X) 0 →+ R₄ :=
  (evalAt s - (leftMul s).comp (evalAt 1)).comp Ext.addEquiv₀.toAddMonoidHom

theorem ordinary_source_zero (z : Ext.{0} X X 0) :
    ordinaryRawReader (z.mapExactFunctor F₄) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X X).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F₄.map f))).app point).hom s -
    s * ((Ext.addEquiv₀ (Ext.mk₀ (F₄.map f))).app point).hom 1 = 0
  rw [native_mk_read]
  change f.hom s - s * f.hom 1 = 0
  have hl := f.hom.map_smul s (1 : R₄)
  change f.hom (s * 1) = s * f.hom 1 at hl
  rw [mul_one] at hl
  rw [hl, sub_self]

def ordinaryReader : Cokernel F₄ X X 0 →+ R₄ :=
  desc F₄ X X 0 ordinaryRawReader ordinary_source_zero

abbrev ordinaryB : Cokernel F₄ X X 0 := Ext.mk₀ (β.app X)

theorem ordinaryB_value : ordinaryReader ordinaryB = b * s - s * b := by
  rw [ordinaryReader, desc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (β.app X))).app point).hom s -
    s * ((Ext.addEquiv₀ (Ext.mk₀ (β.app X))).app point).hom 1 = _
  rw [native_mk_read]
  change b * s - s * (b * 1) = b * s - s * b
  rw [mul_one]

theorem ordinaryB_nonzero : ordinaryB ≠ 0 := by
  intro h
  have hv := ordinaryB_value
  rw [h, ordinaryReader.map_zero] at hv
  exact b_s_noncommuting (sub_eq_zero.mp hv.symm)

def mixedRawReader (a : R₄) : Ext.{1} (F₄.obj X) (F₄.obj X) 0 →+ R₄ :=
  (evalAt a).comp Ext.addEquiv₀.toAddMonoidHom

theorem mixed_source_zero (a c : R₄) (hac : c * a = 0)
    (z : Ext.{0} X X 0) :
    mixedRawReader a
      ((z.mapExactFunctor F₄).comp (Ext.mk₀ ((coefficient₄ c).app X)) (add_zero 0)) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X X).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F₄.map f ≫ (coefficient₄ c).app X))).app point).hom a = 0
  rw [native_mk_read]
  have hl := f.hom.map_smul a (1 : R₄)
  change f.hom (a * 1) = a * f.hom 1 at hl
  rw [mul_one] at hl
  change c * f.hom a = 0
  rw [hl, ← mul_assoc, hac, zero_mul]

def readerR : MixedCokernel α X X 0 →+ R₄ :=
  mixedDesc α X X 0 (mixedRawReader b) (mixed_source_zero b r r_b_zero)

def readerB : MixedCokernel β X X 0 →+ R₄ :=
  mixedDesc β X X 0 (mixedRawReader r) (mixed_source_zero r b b_r_zero)

abbrev mixedB : MixedCokernel α X X 0 := Ext.mk₀ (β.app X)
abbrev mixedR : MixedCokernel β X X 0 := Ext.mk₀ (α.app X)

theorem mixedB_value : readerR mixedB = b := by
  rw [readerR, mixedDesc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (β.app X))).app point).hom b = b
  rw [native_mk_read]
  exact b_square

theorem mixedR_value : readerB mixedR = r := by
  rw [readerB, mixedDesc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (α.app X))).app point).hom r = r
  rw [native_mk_read]
  exact r_square

theorem mixedB_nonzero : mixedB ≠ 0 := by
  intro h
  have hv := mixedB_value
  rw [h, readerR.map_zero] at hv
  exact b_nonzero hv.symm

theorem mixedR_nonzero : mixedR ≠ 0 := by
  intro h
  have hv := mixedR_value
  rw [h, readerB.map_zero] at hv
  exact r_nonzero hv.symm

theorem ordinaryB_killed : fromLeft α X X 0 ordinaryB = 0 := by
  rw [fromLeft_mk, Ext.mk₀_comp_mk₀]
  have hz : β.app X ≫ α.app X = 0 := by
    have h := congrArg (fun η => η.app X) (coefficient₄_comp b r)
    rw [r_b_zero, coefficient₄_zero] at h
    exact h
  rw [hz, Ext.mk₀_zero]
  rfl

end ExtCoefficientMatrixModel
