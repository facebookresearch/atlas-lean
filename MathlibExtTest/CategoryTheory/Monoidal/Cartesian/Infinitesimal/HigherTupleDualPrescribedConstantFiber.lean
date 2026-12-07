/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedConstantFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualPrescribedFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Data.ZMod.Basic

/-!
Over `ZMod 27`, the scalar `3` has nonzero square `9`, but three times that square is zero.
The epsilon entries `1` and `4` have the same image under multiplication by `9`; the entries
`1` and `2` do not, and the actual repeated word `001` excludes this second pair.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualPrescribedConstantFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 27
private abbrev P := 𝟙_ Type
private abbrev R := CommRingObjCat.mk A
private abbrev D := dualNumberObj A
private abbrev aug : CommRingObjCat.mk D ⟶ R := ⟨dualNumberObj.fstHom A⟩
private abbrev L := higherInfinitesimalsTuple A 2 2
private abbrev LD := higherInfinitesimalsTuple D 2 2
private def scalar : P ⟶ A := ↾fun _ ↦ 3
private def eps (v : Fin 2 → A) (i : Fin 2) : P ⟶ A := ↾fun _ ↦ v i
private def native (v : Fin 2 → A) (i : Fin 2) : P ⟶ D :=
  dualNumberObj.mk scalar (eps v i)
private abbrev good : Fin 2 → A := ![1, 4]
private abbrev alternate : Fin 2 → A := ![2, 5]
private abbrev bad : Fin 2 → A := ![1, 2]
private abbrev mixed : Fin 3 → Fin 2 := ![0, 0, 1]

example : scalar PUnit.unit = 3 ∧ scalar PUnit.unit ≠ 0 ∧
    (scalar ^ 2) PUnit.unit = 9 ∧ (scalar ^ 2) PUnit.unit ≠ 0 := by decide

private theorem scalar_words : (∏ _j : Fin 3, scalar) = 0 := by
  rw [Fin.prod_univ_three]
  exact ConcreteCategory.ext_apply fun _ ↦ (by decide : (3 : A) * 3 * 3 = 0)

private def base : P ⟶ L := lift A 2 2 (fun _ ↦ scalar) (fun _ ↦ scalar_words)
private theorem base_coord (i : Fin 2) : base ≫ coord A 2 2 i = scalar :=
  lift_coord A 2 2 _ _ i

private theorem word_read (v : Fin 2 → A) (w : Fin 3 → Fin 2) :
    ((∏ j, native v (w j)) ≫ dualNumberObj.sndHom A) PUnit.unit =
      3 * 3 * v (w 2) + (3 * v (w 1) + v (w 0) * 3) * 3 := by
  simp only [Fin.prod_univ_three, native, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

private theorem good_words (w : Fin 3 → Fin 2) : (∏ j, native good (w j)) = 0 := by
  apply dualNumberObj.hom_ext
  · simp only [Fin.prod_univ_three, native, dualNumberObj.mk_mul_mk,
      dualNumberObj.zero_eq_mk, dualNumberObj.mk_fstHom]
    exact ConcreteCategory.ext_apply fun _ ↦ (by decide : (3 : A) * 3 * 3 = 0)
  · rw [dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom]
    apply ConcreteCategory.ext_apply
    rintro ⟨⟩
    rw [word_read]
    exact (by decide : ∀ i j l : Fin 2,
      (3 : A) * 3 * good l + (3 * good j + good i * 3) * 3 = 0) (w 0) (w 1) (w 2)

private def point : P ⟶ LD := lift D 2 2 (native good) good_words
private def supplied : {x : P ⟶ LD // x ≫ map 2 2 aug = base} :=
  ⟨point, hom_ext A 2 2 fun i ↦ by
    rw [Category.assoc, map_coord 2 2 aug i, ← Category.assoc, base_coord, point, lift_coord]
    exact dualNumberObj.mk_fstHom _ _⟩

private abbrev e :=
  dualPrescribedFiberEquiv_of_constant (R := R) 2 2 (by decide) (by decide) base base_coord
private abbrev original := dualPrescribedFiberEquiv (R := R) 2 2 base

private theorem forward (i : Fin 2) : (e supplied).val i PUnit.unit = good i := by
  change (original supplied).val i PUnit.unit = _
  change (point ≫ coord D 2 2 i ≫ dualNumberObj.sndHom A) PUnit.unit = _
  rw [← Category.assoc, point, lift_coord, native, dualNumberObj.mk_sndHom]
  rfl

example : (e supplied).val 0 PUnit.unit = 1 ∧ (e supplied).val 1 PUnit.unit = 4 :=
  ⟨(forward 0).trans (by decide), (forward 1).trans (by decide)⟩

private def input : {b : Fin 2 → (P ⟶ A) //
    (∀ i, ((2 + 1 : ℕ) : P ⟶ A) * scalar ^ 2 * b i = 0) ∧
    (∀ i j, scalar ^ 2 * (b i - b j) = 0)} :=
  ⟨eps alternate, ⟨fun i ↦ ConcreteCategory.ext_apply fun _ ↦
    (by decide : ∀ j : Fin 2, (3 : A) * 3 ^ 2 * alternate j = 0) i,
    fun i j ↦ by
      rw [sub_eq_add_neg]
      exact ConcreteCategory.ext_apply fun _ ↦
        (by decide : ∀ i j : Fin 2, (3 : A) ^ 2 * (alternate i + -alternate j) = 0) i j⟩⟩

private def linearInput : {b : Fin 2 → (P ⟶ A) // ∀ w : Fin 3 → Fin 2,
    (∑ j, b (w j) * ∏ l ∈ Finset.univ.erase j, base ≫ coord A 2 2 (w l)) = 0} :=
  ⟨eps alternate, fun w ↦ by
    simp only [base_coord, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_three]
    exact ConcreteCategory.ext_apply fun _ ↦
      (by decide : ∀ i j l : Fin 2,
        alternate i * (3 : A) ^ 2 + alternate j * 3 ^ 2 + alternate l * 3 ^ 2 = 0)
        (w 0) (w 1) (w 2)⟩

private theorem inverse_entry (i : Fin 2) : (e.symm input).val ≫ coord D 2 2 i =
    native alternate i := by
  have h : (e.symm input).val = (original.symm linearInput).val := by
    unfold e dualPrescribedFiberEquiv_of_constant
    rfl
  rw [h]
  unfold original dualPrescribedFiberEquiv
  simp only [Equiv.coe_fn_symm_mk, lift_coord, base_coord, linearInput, native]

example :
    ((e.symm input).val ≫ coord D 2 2 0 ≫ dualNumberObj.fstHom A) PUnit.unit = 3 ∧
    ((e.symm input).val ≫ coord D 2 2 0 ≫ dualNumberObj.sndHom A) PUnit.unit = 2 ∧
    ((e.symm input).val ≫ coord D 2 2 1 ≫ dualNumberObj.sndHom A) PUnit.unit = 5 := by
  rw [← Category.assoc, inverse_entry 0, ← Category.assoc, inverse_entry 0,
    ← Category.assoc, inverse_entry 1]
  simp only [native, dualNumberObj.mk_fstHom, dualNumberObj.mk_sndHom]
  decide

example : ((∏ j, native good (mixed j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 0 ∧
    ((∏ j, native bad (mixed j)) ≫ dualNumberObj.sndHom A) PUnit.unit = 9 := by
  rw [word_read, word_read]
  decide

example : ¬ ∃ x : {x : P ⟶ LD // x ≫ map 2 2 aug = base},
    ∀ i, x.val ≫ coord D 2 2 i ≫ dualNumberObj.sndHom A = eps bad i := by
  rintro ⟨x, h⟩
  have read (i : Fin 2) : x.val ≫ coord D 2 2 i = native bad i := by
    apply dualNumberObj.hom_ext
    · have hbase := congrArg (fun f : P ⟶ L ↦ f ≫ coord A 2 2 i) x.property
      rw [Category.assoc, map_coord 2 2 aug i, ← Category.assoc, base_coord] at hbase
      rw [native, dualNumberObj.mk_fstHom]
      exact hbase
    · rw [native, dualNumberObj.mk_sndHom, Category.assoc]
      exact h i
  have hz := prod_coord D 2 2 x.val mixed
  simp only [read] at hz
  have he := congrArg (fun f : P ⟶ D ↦ (f ≫ dualNumberObj.sndHom A) PUnit.unit) hz
  rw [word_read, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at he
  exact (by decide : (9 : A) ≠ 0) he

end HigherTupleDualPrescribedConstantFiberTests
