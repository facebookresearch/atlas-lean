/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordReflection
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DualNumber
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-! With at least two labels, the first-order tuple square for dual-number augmentation
is a pullback precisely over a reduced base. A square-zero base element and epsilon on
different labels detect the obstruction through their mixed product. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u

local notation "aug[" R "]" =>
  (CommRingObjCat.Hom.mk (dualNumberObj.fstHom (CommRingObjCat.X R)) :
    CommRingObjCat.mk (dualNumberObj (CommRingObjCat.X R)) ⟶ R)

local notation "inc[" A "," n "]" =>
  (polynomialLocus.ι A (Int.castRingHom (𝟙_ _ ⟶ A))
    (higherInfinitesimalEquations 1 n) : higherInfinitesimalsTuple A 1 n ⟶ ∏ᶜ fun _ : Fin n ↦ A)

/-- In `Type`, at arity `n + 2`, the original first-order tuple square for the dual-number
augmentation is a pullback exactly when the base ring is reduced. The base ring here is the
canonical ring of global elements of the ring object. -/
theorem isPullback_dualAugmentation_firstOrder_iff_isReduced
    (R : CommRingObjCat (Type u)) (n : ℕ) :
    IsPullback (map 1 (n + 2) (aug[R])) (inc[dualNumberObj R.X,n + 2]) (inc[R.X,n + 2])
      (Limits.Pi.map fun _ : Fin (n + 2) ↦ dualNumberObj.fstHom R.X) ↔
        IsReduced (𝟙_ (Type u) ⟶ R.X) := by
  rw [show IsReduced (𝟙_ (Type u) ⟶ R.X) ↔ _ from
    isReduced_iff_pow_one_lt 2 (by decide)]
  rw [isPullback_map_iff_reflects_words]
  constructor
  · intro reflect a ha
    rw [pow_two] at ha
    let x (i : Fin (n + 2)) : 𝟙_ (Type u) ⟶ dualNumberObj R.X :=
      if i = 0 then dualNumberObj.mk a 0 else dualNumberObj.mk 0 1
    have hx (i : Fin (n + 2)) :
        x i ≫ (aug[R]).hom = if i = 0 then a else 0 := by
      by_cases hi : i = 0 <;> simp only [x, hi, ite_true, ite_false, dualNumberObj.mk_fstHom]
    have target (w : Fin 2 → Fin (n + 2)) : (∏ j, x (w j) ≫ (aug[R]).hom) = 0 := by
      rw [Fin.prod_univ_two, hx, hx]
      by_cases h₀ : w 0 = 0 <;> by_cases h₁ : w 1 = 0 <;>
        simp only [h₀, h₁, ite_true, ite_false, zero_mul, mul_zero, ha]
    let mixed (j : Fin 2) : Fin (n + 2) := if j = 0 then 0 else 1
    have e := reflect _ x target mixed
    rw [Fin.prod_univ_two] at e
    have e₀ : x (mixed 0) = dualNumberObj.mk a 0 := rfl
    have e₁ : x (mixed 1) = dualNumberObj.mk 0 1 := by
      have h₂ : (1 : Fin 2) ≠ 0 := by decide
      have hn : (1 : Fin (n + 2)) ≠ 0 := by
        intro h
        have e := congrArg Fin.val h
        change 1 = 0 at e
        contradiction
      simp only [x, mixed, h₂, hn, ite_false]
    rw [e₀, e₁, dualNumberObj.mk_mul_mk, mul_zero, mul_one, zero_mul, add_zero] at e
    have h := congrArg (fun z ↦ z ≫ dualNumberObj.sndHom R.X) e
    rw [dualNumberObj.mk_sndHom, dualNumberObj.zero_eq_mk, dualNumberObj.mk_sndHom] at h
    exact h
  · intro reduced T x target w
    have body (i : Fin (n + 2)) : x i ≫ dualNumberObj.fstHom R.X = 0 := by
      apply ConcreteCategory.hom_ext
      intro t
      let q : 𝟙_ (Type u) ⟶ T := ↾fun _ ↦ t
      let a := x i ≫ dualNumberObj.fstHom R.X
      have e := target (fun _ ↦ i)
      rw [Fin.prod_univ_two] at e
      have ha : a * a = 0 := e
      have hq : (q ≫ a) ^ 2 = 0 := by
        rw [pow_two, ← MonObj.comp_mul, ha, AddMonObj.comp_zero]
      have eq := ConcreteCategory.congr_hom (reduced _ hq) PUnit.unit
      exact eq
    have recPoint (i : Fin (n + 2)) :
        x i = dualNumberObj.mk 0 (x i ≫ dualNumberObj.sndHom R.X) :=
      (dualNumberObj.mk_fstHom_sndHom (x i)).symm.trans
        (congrArg (fun a ↦ dualNumberObj.mk a (x i ≫ dualNumberObj.sndHom R.X)) (body i))
    rw [Fin.prod_univ_two, recPoint (w 0), recPoint (w 1), dualNumberObj.mk_mul_mk]
    simp only [mul_zero, zero_mul, add_zero, ← dualNumberObj.zero_eq_mk]

end CategoryTheory.higherInfinitesimalsTuple
