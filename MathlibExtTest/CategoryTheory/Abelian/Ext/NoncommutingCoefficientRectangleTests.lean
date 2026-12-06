/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelCoefficientRectangle
import MathlibExt.CategoryTheory.Abelian.Ext.FunctorImageCokernelMixedUniversal
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Abel

/-!
# Noncommuting finite matrix coefficients

The coefficients are the actual matrix ring over `Z/4`. Forgetting its module
action and then taking constant two-point diagrams is exact. The source Ext
world is zero and the diagram Ext world is one. Source-linear endomorphisms
commute with left coefficient actions. A swap action and a projection do not commute, so the swap gives a
nonzero degree-zero Ext-image quotient class before any comparison is used.

The lower coefficient is constructed by conjugating the projection by the
swap. Its square is then proved from matrix multiplication. The two cospan
routes give a nonzero composite mixed class, and the native pushout comparison
computes that class. Replacing the conjugated corner by the original projection
breaks the required square. The actual matrix reduction `Z/4 → Z/2` is a
nonidentity source-module morphism and retains a nonzero reduced mixed class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.Abelian.Ext.FunctorImageCokernel

namespace NoncommutingCoefficientRectangleTests

private abbrev R := Matrix (Fin 2) (Fin 2) (ZMod 4)
private abbrev S := Matrix (Fin 2) (Fin 2) (ZMod 2)
private abbrev C := ModuleCat.{0} R
private abbrev Base := AddCommGrpCat.{0}
private abbrev I := Discrete (Fin 2)
private abbrev D := I ⥤ Base
private abbrev U : C ⥤ Base := forget₂ C Base
private abbrev constant : Base ⥤ D := Functor.const I
private abbrev F : C ⥤ D := U ⋙ constant
private abbrev point : I := Discrete.mk 0
private instance : constant.Additive where
  map_add {X Y f g} := by
    apply NatTrans.ext
    intro i
    rfl
private abbrev X : C := ModuleCat.of R R
private instance : HasExt.{1} D := HasExt.standard _

private def r : R := !![1, 0; 0, 0]
private def s : R := !![0, 1; 1, 0]
private def b : R := s * r * s
private def Φ : R →+* S :=
  (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).mapMatrix
private abbrev Y : C := (ModuleCat.restrictScalars Φ).obj (ModuleCat.of S S)

private theorem s_square : s * s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [s, Matrix.mul_apply, Fin.sum_univ_two]

private theorem r_b_zero : r * b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [r, s, b, Matrix.mul_apply, Fin.sum_univ_two]

private theorem b_square : b * b = b := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [r, s, b, Matrix.mul_apply, Fin.sum_univ_two]

private theorem b_nonzero : b ≠ 0 := by
  intro h
  have hb := congrArg (fun a : R => a 1 1) h
  norm_num [r, s, b, Matrix.mul_apply, Fin.sum_univ_two] at hb

private theorem b_s : b * s = s * r := by
  rw [b, mul_assoc, s_square, mul_one]

private theorem r_s_noncommuting : r * s ≠ s * r := by
  intro h
  have hb := congrArg (fun a : R => a 0 1) h
  norm_num [r, s, Matrix.mul_apply, Fin.sum_univ_two] at hb

private def coefficient (a : R) : F ⟶ F :=
  whiskerRight ((ModuleCat.smulNatTrans R) a).asHom constant

private theorem coefficient_apply (a : R) (M : C) (x : M) :
    (((coefficient a).app M).app point).hom x = a • x := rfl

private theorem coefficient_comp (a c : R) :
    coefficient a ≫ coefficient c = coefficient (c * a) := by
  apply NatTrans.ext
  intro M
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  change c • (a • x) = (c * a) • x
  exact (mul_smul c a x).symm

private abbrev α := coefficient r
private abbrev τ := coefficient s
private abbrev σ := coefficient s
private abbrev β := coefficient b
private abbrev θ := α ≫ τ

private theorem actual_square : α ≫ τ = σ ≫ β := by
  rw [coefficient_comp, coefficient_comp, b_s]

private theorem bad_square : α ≫ τ ≠ σ ≫ α := by
  intro h
  have hc := congrArg (fun η => ((η.app X).app point).hom (1 : R)) h
  change s * (r * 1) = r * (s * 1) at hc
  rw [mul_one, mul_one] at hc
  exact r_s_noncommuting hc.symm

private theorem native_mk_read {A B : D} (f : A ⟶ B) :
    Ext.addEquiv₀ (Ext.mk₀ f : Ext.{1} A B 0) = f := by
  change Ext.addEquiv₀ (Ext.addEquiv₀.symm f) = f
  exact AddEquiv.apply_symm_apply _ _

private def evalAt (a : R) : (F.obj X ⟶ F.obj X) →+ R where
  toFun f := (f.app point).hom a
  map_zero' := rfl
  map_add' f g := rfl

private def leftMul (a : R) : R →+ R where
  toFun x := a * x
  map_zero' := mul_zero a
  map_add' x y := mul_add a x y

private def obstructionReader : Ext.{1} (F.obj X) (F.obj X) 0 →+ R :=
  (evalAt r - (leftMul r).comp (evalAt 1)).comp Ext.addEquiv₀.toAddMonoidHom

private theorem source_reader_zero (z : Ext.{0} X X 0) :
    obstructionReader (z.mapExactFunctor F) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X X).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F.map f))).app point).hom r -
    r * ((Ext.addEquiv₀ (Ext.mk₀ (F.map f))).app point).hom 1 = 0
  rw [native_mk_read]
  change f.hom r - r * f.hom 1 = 0
  have hl := f.hom.map_smul r (1 : R)
  change f.hom (r * 1) = r * f.hom 1 at hl
  rw [mul_one] at hl
  rw [hl, sub_self]

private def ordinaryReader : Cokernel F X X 0 →+ R :=
  desc F X X 0 obstructionReader source_reader_zero

private abbrev rawSwap : Ext.{1} (F.obj X) (F.obj X) 0 := Ext.mk₀ (τ.app X)
private abbrev initialClass : Cokernel F X X 0 := rawSwap

private theorem initial_value : ordinaryReader initialClass = s * r - r * s := by
  rw [ordinaryReader, desc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (τ.app X))).app point).hom r -
    r * ((Ext.addEquiv₀ (Ext.mk₀ (τ.app X))).app point).hom 1 = _
  rw [native_mk_read]
  change s * r - r * (s * 1) = s * r - r * s
  rw [mul_one]

private theorem initial_nonzero : initialClass ≠ 0 := by
  intro h
  have hv := initial_value
  rw [h, ordinaryReader.map_zero] at hv
  have he : s * r = r * s := sub_eq_zero.mp hv.symm
  exact r_s_noncommuting he.symm

private def mixedEval : Ext.{1} (F.obj X) (F.obj X) 0 →+ R :=
  (evalAt b).comp Ext.addEquiv₀.toAddMonoidHom

private theorem mixed_source_zero (z : Ext.{0} X X 0) :
    mixedEval ((z.mapExactFunctor F).comp (Ext.mk₀ (θ.app X)) (add_zero 0)) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X X).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F.map f ≫ θ.app X))).app point).hom b = 0
  rw [native_mk_read]
  have hl := f.hom.map_smul b (1 : R)
  change f.hom (b * 1) = b * f.hom 1 at hl
  rw [mul_one] at hl
  change s * (r * f.hom b) = 0
  rw [hl, ← mul_assoc r b (f.hom 1), r_b_zero, zero_mul, mul_zero]

private def compositeReader : MixedCokernel θ X X 0 →+ R :=
  mixedDesc θ X X 0 mixedEval mixed_source_zero

private abbrev rawComposite : Ext.{1} (F.obj X) (F.obj X) 0 := Ext.mk₀ (β.app X)
private abbrev compositeClass : MixedCokernel θ X X 0 := rawComposite

private theorem composite_value : compositeReader compositeClass = b := by
  rw [compositeReader, mixedDesc_mk]
  change ((Ext.addEquiv₀ (Ext.mk₀ (β.app X))).app point).hom b = b
  rw [native_mk_read]
  change b * b = b
  exact b_square

private theorem composite_nonzero : compositeClass ≠ 0 := by
  intro h
  have hv := composite_value
  rw [h, compositeReader.map_zero] at hv
  exact b_nonzero hv.symm

private theorem upper_two_steps :
    extendRight α τ X X 0 (fromLeft α X X 0 initialClass) = compositeClass := by
  rw [fromLeft_mk, extendRight_mk, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  apply congrArg (fun f => (Ext.mk₀ f : MixedCokernel θ X X 0))
  apply NatTrans.ext
  intro i
  apply AddCommGrpCat.ext
  intro x
  change s • (r • (s • x)) = b • x
  simp only [smul_smul]
  rfl

private abbrev P : Cᵒᵖ × C := (Opposite.op X, X)
private def lowerRoute : MixedCokernel θ X X 0 :=
  ((eqToHom (congrArg (fun a => mixedFamily a 0) actual_square.symm)).app P).hom
    (extendRight σ β X X 0 (fromLeft σ X X 0 initialClass))

private theorem lower_two_steps : lowerRoute = compositeClass := by
  have hf := coefficientRectangle_source_condition α τ σ β actual_square 0
  have hv := ConcreteCategory.congr_hom (congrArg (fun η => η.app P) hf) initialClass
  exact hv.symm.trans upper_two_steps

private abbrev comparison := sourceRectangleComparison α τ σ β actual_square 0
private def pushoutClass :
    (pushout (fromLeftFamily α 0) (fromLeftFamily σ 0)).obj P :=
  ((pushout.inl (fromLeftFamily α 0) (fromLeftFamily σ 0)).app P).hom
    (fromLeft α X X 0 initialClass)

private theorem comparison_value : (comparison.app P).hom pushoutClass = compositeClass := by
  have hf := sourceRectangleComparison_inl α τ σ β actual_square 0
  have hv := ConcreteCategory.congr_hom (congrArg (fun η => η.app P) hf)
    (fromLeft α X X 0 initialClass)
  exact hv.trans upper_two_steps

private def reductionLinear : X →ₗ[R] Y where
  toFun a := Φ a
  map_add' a c := Φ.map_add a c
  map_smul' a c := Φ.map_mul a c

private def reduction : X ⟶ Y := ModuleCat.ofHom reductionLinear

private theorem reduction_one : reduction.hom (1 : R) = (1 : S) := Φ.map_one

private theorem reduction_nonzero : reduction ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R)
  rw [reduction_one] at hv
  change (1 : S) = 0 at hv
  have h00 := congrArg (fun a : S => a 0 0) hv
  norm_num at h00

private def reducedEval : Ext.{1} (F.obj X) (F.obj Y) 0 →+ S :=
  (AddMonoidHom.mk' (fun f : F.obj X ⟶ F.obj Y => (f.app point).hom b) (by intros; rfl)).comp
    Ext.addEquiv₀.toAddMonoidHom

private theorem reduced_source_zero (z : Ext.{0} X Y 0) :
    reducedEval ((z.mapExactFunctor F).comp (Ext.mk₀ (θ.app Y)) (add_zero 0)) = 0 := by
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective X Y).surjective z
  rw [← hf, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (F.map f ≫ θ.app Y))).app point).hom b = 0
  rw [native_mk_read]
  have hl := f.hom.map_smul b (1 : R)
  change f.hom (b * 1) = b • f.hom 1 at hl
  rw [mul_one] at hl
  change s • (r • f.hom b) = 0
  rw [hl, smul_smul, smul_smul, mul_assoc, r_b_zero, mul_zero, zero_smul]

private def reducedReader : MixedCokernel θ X Y 0 →+ S :=
  mixedDesc θ X Y 0 reducedEval reduced_source_zero
private abbrev reducedClass : MixedCokernel θ X Y 0 :=
  ((mixedFamily θ 0).map (Prod.mkHom (𝟙 (Opposite.op X)) reduction)).hom compositeClass
private abbrev lowerReducedClass : MixedCokernel θ X Y 0 :=
  ((mixedFamily θ 0).map (Prod.mkHom (𝟙 (Opposite.op X)) reduction)).hom lowerRoute

private theorem two_reduced_routes : lowerReducedClass = reducedClass :=
  congrArg (fun q => ((mixedFamily θ 0).map
    (Prod.mkHom (𝟙 (Opposite.op X)) reduction)).hom q) lower_two_steps

private theorem reduced_value : reducedReader reducedClass = Φ b := by
  rw [mixedFamily_map_mk, F.map_id, Ext.mk₀_id_comp, reducedReader, mixedDesc_mk,
    Ext.mk₀_comp_mk₀]
  change ((Ext.addEquiv₀ (Ext.mk₀ (β.app X ≫ F.map reduction))).app point).hom b = Φ b
  rw [native_mk_read]
  change Φ (b * b) = Φ b
  rw [b_square]

private theorem reduced_nonzero : reducedClass ≠ 0 := by
  intro h
  have hv := reduced_value
  rw [h, reducedReader.map_zero] at hv
  have h11 := congrArg (fun a : S => a 1 1) hv
  norm_num [Φ, r, s, b, Matrix.mul_apply, Fin.sum_univ_two] at h11

example : initialClass ≠ 0 ∧ (α ≫ τ ≠ σ ≫ α) ∧
    (α ≫ τ = σ ≫ β) ∧ compositeClass ≠ 0 ∧
    compositeReader compositeClass = b ∧
    extendRight α τ X X 0 (fromLeft α X X 0 initialClass) = compositeClass ∧
    lowerRoute = compositeClass ∧
    (comparison.app P).hom pushoutClass = compositeClass ∧
    reduction.hom (1 : R) = (1 : S) ∧ reduction ≠ 0 ∧
    reducedReader reducedClass = Φ b ∧ reducedClass ≠ 0 ∧
    lowerReducedClass = reducedClass :=
  ⟨initial_nonzero, bad_square, actual_square, composite_nonzero, composite_value,
    upper_two_steps, lower_two_steps, comparison_value, reduction_one, reduction_nonzero,
    reduced_value, reduced_nonzero, two_reduced_routes⟩

end NoncommutingCoefficientRectangleTests
