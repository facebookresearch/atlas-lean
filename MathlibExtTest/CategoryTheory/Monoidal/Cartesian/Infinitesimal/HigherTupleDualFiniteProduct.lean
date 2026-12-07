/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleDualFiniteProduct
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# A mixed product of two residue rings at intermediate arity

At order three and arity two the original augmentation square over `ZMod 4`
is cartesian. In the `ZMod 16` factor the mixed quartic `0001` has a nonzero
infinitesimal coefficient, although every scalar quartic is zero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleDualFiniteProductTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def factors (j : Fin 2) : Type := if j = 0 then ZMod 4 else ZMod 16

private instance (j : Fin 2) : CommRing (factors j) := by
  unfold factors
  split <;> infer_instance

private abbrev Product := (j : Fin 2) → factors j
private abbrev R := CommRingObjCat.mk Product
private abbrev S (j : Fin 2) := CommRingObjCat.mk (factors j)
private abbrev P := 𝟙_ Type

private def project (j : Fin 2) : R ⟶ S j where
  hom := ↾fun x ↦ x j
  isRingHom :=
    { zero_hom := by apply ConcreteCategory.hom_ext; intro; rfl
      one_hom := by apply ConcreteCategory.hom_ext; intro; rfl
      add_hom := by apply ConcreteCategory.hom_ext; intro; rfl
      mul_hom := by apply ConcreteCategory.hom_ext; intro; rfl }

private def evalAtPoint (A : Type) [CommRing A] : (P ⟶ A) ≃+* A where
  toFun f := f PUnit.unit
  invFun x := ↾fun _ ↦ x
  left_inv _ := ConcreteCategory.hom_ext _ _ (fun ⟨⟩ ↦ rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def representation : (P ⟶ Product) ≃+* ((j : Fin 2) → (P ⟶ factors j)) :=
  (evalAtPoint Product).trans (RingEquiv.piCongrRight fun j ↦ (evalAtPoint (factors j)).symm)

private theorem representation_reads (a : P ⟶ Product) (j : Fin 2) :
    representation a j = a ≫ (project j).hom := by
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  rfl

private abbrev aug (A : Type) [CommRing A] :
    CommRingObjCat.mk (dualNumberObj A) ⟶ CommRingObjCat.mk A :=
  ⟨dualNumberObj.fstHom A⟩
local notation "inc[" A "]" =>
  (polynomialLocus.ι A (Int.castRingHom (P ⟶ A)) (higherInfinitesimalEquations 3 2) :
    higherInfinitesimalsTuple A 3 2 ⟶ ∏ᶜ fun _ : Fin 2 ↦ A)
local notation "Cart[" A "]" =>
  IsPullback (map 3 2 (aug A)) (inc[dualNumberObj A]) (inc[A])
    (Limits.Pi.map fun _ : Fin 2 ↦ dualNumberObj.fstHom A)

private def scalar : P ⟶ Product := ↾fun _ ↦ 2
private def direction (i : Fin 2) : P ⟶ Product := ↾fun _ ↦ if i = 1 then 1 else 0
private def scalarAt (j : Fin 2) : P ⟶ factors j := scalar ≫ (project j).hom
private def directionAt (j i : Fin 2) : P ⟶ factors j := direction i ≫ (project j).hom
private def entries (i : Fin 2) : P ⟶ dualNumberObj Product :=
  dualNumberObj.mk scalar (direction i)
private def entriesAt (j i : Fin 2) : P ⟶ dualNumberObj (factors j) :=
  dualNumberObj.mk (scalarAt j) (directionAt j i)

private theorem scalarWords (_w : Fin 4 → Fin 2) : (∏ _ : Fin 4, scalar) = 0 := by
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  funext j
  fin_cases j <;> rfl

private theorem scalarWordsAt (j : Fin 2) (_w : Fin 4 → Fin 2) :
    (∏ _ : Fin 4, scalarAt j) = 0 := by
  rw [Fin.prod_univ_four]
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  fin_cases j <;> rfl

private def mixedWord : Fin 4 → Fin 2 := ![0, 0, 0, 1]

/-- The first projection of the original mixed word coefficient vanishes. -/
example : (((∏ j, entries (mixedWord j)) ≫ dualNumberObj.sndHom Product) ≫
    (project 0).hom) PUnit.unit = (0 : ZMod 4) := by
  rw [Fin.prod_univ_four]
  simp only [entries, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

private theorem bad_read : (((∏ j, entries (mixedWord j)) ≫ dualNumberObj.sndHom Product) ≫
    (project 1).hom) PUnit.unit = (8 : ZMod 16) := by
  rw [Fin.prod_univ_four]
  simp only [entries, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

private theorem bad_factor_read :
    ((∏ j, entriesAt 1 (mixedWord j)) ≫ dualNumberObj.sndHom (factors 1)) PUnit.unit =
      (8 : ZMod 16) := by
  rw [Fin.prod_univ_four]
  simp only [entriesAt, dualNumberObj.mk_mul_mk, dualNumberObj.mk_sndHom]
  rfl

private theorem notCartProduct : ¬ Cart[Product] := by
  intro h
  have hscalar (w : Fin 4 → Fin 2) : (∏ j, entries (w j) ≫ (aug Product).hom) = 0 := by
    simpa only [entries, dualNumberObj.mk_fstHom] using scalarWords w
  have hz := (isPullback_map_iff_reflects_words 3 2 (aug Product)).mp h P entries hscalar mixedWord
  have hv := congrArg (fun g : P ⟶ dualNumberObj Product ↦
    ((g ≫ dualNumberObj.sndHom Product) ≫ (project 1).hom) PUnit.unit) hz
  exact (by decide : (8 : ZMod 16) ≠ 0) (bad_read.symm.trans hv)

private theorem notCartSecond : ¬ Cart[factors 1] := by
  intro h
  have hs (w : Fin 4 → Fin 2) : (∏ j, entriesAt 1 (w j) ≫ (aug (factors 1)).hom) = 0 := by
    simpa only [entriesAt, dualNumberObj.mk_fstHom] using scalarWordsAt 1 w
  have hz := (isPullback_map_iff_reflects_words 3 2 (aug (factors 1))).mp
    h P (entriesAt 1) hs mixedWord
  have hv := congrArg (fun g : P ⟶ dualNumberObj (factors 1) ↦
    (g ≫ dualNumberObj.sndHom (factors 1)) PUnit.unit) hz
  exact (by decide : (8 : ZMod 16) ≠ 0) (bad_factor_read.symm.trans hv)

private theorem pair_zero (a b : ZMod 4) (ha : a ^ 4 = 0) (hb : b ^ 4 = 0) : a * b = 0 :=
  (by decide : ∀ x y : ZMod 4, x ^ 4 = 0 → y ^ 4 = 0 → x * y = 0) a b ha hb

private theorem good_reflection (T : Type) (x : Fin 2 → (T ⟶ dualNumberObj (factors 0)))
    (hx : ∀ w : Fin 4 → Fin 2, (∏ j, x (w j) ≫ (aug (factors 0)).hom) = 0)
    (w : Fin 4 → Fin 2) : (∏ j, x (w j)) = 0 := by
  let a (i : Fin 2) := x i ≫ dualNumberObj.fstHom (factors 0)
  let b (i : Fin 2) := x i ≫ dualNumberObj.sndHom (factors 0)
  have entry (i : Fin 2) : x i = dualNumberObj.mk (a i) (b i) :=
    (dualNumberObj.mk_fstHom_sndHom (x i)).symm
  have pure (i : Fin 2) (t : T) : (a i t : ZMod 4) ^ 4 = 0 := by
    have h := hx (fun _ ↦ i)
    rw [Fin.prod_univ_four] at h
    have ht := ConcreteCategory.congr_hom h t
    change a i t * a i t * a i t * a i t = 0 at ht
    simpa only [pow_succ, pow_zero, one_mul] using ht
  rw [Fin.prod_univ_four]
  simp only [entry, dualNumberObj.mk_mul_mk, dualNumberObj.zero_eq_mk]
  apply dualNumberObj.hom_ext
  · simp only [dualNumberObj.mk_fstHom]
    exact (Fin.prod_univ_four (fun j ↦ a (w j))).symm.trans (hx w)
  · simp only [dualNumberObj.mk_sndHom]
    apply ConcreteCategory.hom_ext
    intro t
    let a₀ : ZMod 4 := a (w 0) t
    let a₁ : ZMod 4 := a (w 1) t
    let a₂ : ZMod 4 := a (w 2) t
    let a₃ : ZMod 4 := a (w 3) t
    let b₀ : ZMod 4 := b (w 0) t
    let b₁ : ZMod 4 := b (w 1) t
    let b₂ : ZMod 4 := b (w 2) t
    let b₃ : ZMod 4 := b (w 3) t
    change a₀ * a₁ * a₂ * b₃ +
      (a₀ * a₁ * b₂ + (a₀ * b₁ + b₀ * a₁) * a₂) * a₃ = 0
    calc
      _ = (a₀ * a₁) * (a₂ * b₃ + b₂ * a₃) + (a₂ * a₃) * (a₀ * b₁ + b₀ * a₁) := by ring
      _ = 0 := by rw [pair_zero a₀ a₁ (pure (w 0) t) (pure (w 1) t),
        pair_zero a₂ a₃ (pure (w 2) t) (pure (w 3) t), zero_mul, zero_mul, add_zero]

private theorem cartFirst : Cart[factors 0] :=
  (isPullback_map_iff_reflects_words 3 2 (aug (factors 0))).mpr good_reflection

private theorem good_words (w : Fin 4 → Fin 2) : (∏ j, entriesAt 0 (w j)) = 0 := by
  apply good_reflection P (entriesAt 0) _ w
  intro v
  simpa only [entriesAt, dualNumberObj.mk_fstHom] using scalarWordsAt 0 v

private def goodLift : P ⟶ higherInfinitesimalsTuple (dualNumberObj (factors 0)) 3 2 :=
  lift _ 3 2 (entriesAt 0) good_words

/-- The good factor has a native lift retaining the nonzero first-order direction. -/
example : (goodLift ≫ coord _ 3 2 (1 : Fin 2)) PUnit.unit = ((2, 1) : ZMod 4 × ZMod 4) := by
  rw [goodLift, lift_coord]
  rfl

private def goodBase : P ⟶ higherInfinitesimalsTuple (factors 0) 3 2 :=
  lift _ 3 2 (fun _ ↦ scalarAt 0) (scalarWordsAt 0)

/-- The lifted point projects to the original scalar tuple under the native augmentation. -/
example : goodLift ≫ map 3 2 (aug (factors 0)) = goodBase := by
  apply hom_ext (factors 0) 3 2
  intro i
  rw [Category.assoc, map_coord, ← Category.assoc, goodLift, goodBase, lift_coord, lift_coord]
  exact dualNumberObj.mk_fstHom _ _

/-- The two factor squares and their product are checked without using the product criterion. -/
example : Cart[factors 0] ∧ ¬ Cart[factors 1] ∧ ¬ Cart[Product] :=
  ⟨cartFirst, notCartSecond, notCartProduct⟩

/-- The factorwise criterion is then applied to the actual product representation. -/
example : Cart[Product] ↔ ∀ j : Fin 2, Cart[factors j] :=
  isPullback_dualAugmentation_iff_factors R S project representation representation_reads
    3 2 (by decide) (by decide)

end HigherTupleDualFiniteProductTests
