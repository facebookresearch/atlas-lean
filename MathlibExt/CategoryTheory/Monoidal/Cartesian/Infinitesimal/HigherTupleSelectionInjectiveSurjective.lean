/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectionImage
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Injectivity and surjectivity of higher tuple selection at a stage

A nonzero scalar infinitesimal can be placed on any one coordinate axis. Thus an omitted
label prevents selection from being injective, and a repeated label prevents it from being
surjective. The two converse implications do not require a nonzero infinitesimal.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ)

private theorem exists_axis (n : ℕ) [HasProduct (fun _ : Fin n ↦ R)]
    [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]
    {T : C} (a : T ⟶ R) (ha : a ^ (k + 1) = 0) (j : Fin n) :
    ∃ x : T ⟶ higherInfinitesimalsTuple R k n,
      ∀ l, x ≫ coord R k n l = if l = j then a else 0 := by
  let values (l : Fin n) := if l = j then a else 0
  have words (w : Fin (k + 1) → Fin n) : (∏ i, values (w i)) = 0 := by
    classical
    by_cases h : ∃ i, w i ≠ j
    · obtain ⟨i, hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    · have he (i : Fin (k + 1)) : w i = j := by
        by_contra hi
        exact h ⟨i, hi⟩
      simp only [values, he, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ha]
  exact ⟨lift R k n values words, fun l ↦ lift_coord R k n values words l⟩

variable {m n : ℕ}
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]
  [HasEqualizer ((𝟙 R : R ⟶ R) ^ (k + 1)) (0 : R ⟶ R)]

/-- At a stage with a nonzero scalar infinitesimal of the same order, native selection is
injective on generalized points exactly when every source label is selected. -/
theorem injective_select_iff_surjective {T : C} (s : T ⟶ higherInfinitesimals R k)
    (hs : s ≫ higherInfinitesimals.ι R k ≠ 0) (f : Fin m → Fin n) :
    Function.Injective (fun x : T ⟶ higherInfinitesimalsTuple R k n ↦ x ≫ select R k f) ↔
      Function.Surjective f := by
  classical
  constructor
  · intro h
    by_contra hf
    obtain ⟨j, hj⟩ := not_forall.mp hf
    let a := s ≫ higherInfinitesimals.ι R k
    obtain ⟨x, hx⟩ := exists_axis R k n a (higherInfinitesimals.comp_ι_pow R k s) j
    obtain ⟨y, hy⟩ := exists_axis R k n (0 : T ⟶ R) (zero_pow (Nat.succ_ne_zero k)) j
    have he : x ≫ select R k f = y ≫ select R k f := by
      apply higherInfinitesimalsTuple.hom_ext R k m
      intro i
      have hi : f i ≠ j := fun eq ↦ hj ⟨i, eq⟩
      simp only [Category.assoc, select_coord, hx, hy, ite_eq_right hi]
    have hz := congrArg (fun z : T ⟶ higherInfinitesimalsTuple R k n ↦ z ≫ coord R k n j) (h he)
    rw [hx, hy, ite_eq_left rfl, ite_eq_left rfl] at hz
    exact hs hz
  · intro hf x y hxy
    apply higherInfinitesimalsTuple.hom_ext R k n
    intro j
    obtain ⟨i, rfl⟩ := hf j
    simpa only [Category.assoc, select_coord] using
      congrArg (fun z : T ⟶ higherInfinitesimalsTuple R k m ↦ z ≫ coord R k m i) hxy

/-- At a stage with a nonzero scalar infinitesimal of the same order, native selection is
surjective on generalized points exactly when the label map has no repetitions. -/
theorem surjective_select_iff_injective {T : C} (s : T ⟶ higherInfinitesimals R k)
    (hs : s ≫ higherInfinitesimals.ι R k ≠ 0) (f : Fin m → Fin n) :
    Function.Surjective (fun x : T ⟶ higherInfinitesimalsTuple R k n ↦ x ≫ select R k f) ↔
      Function.Injective f := by
  constructor
  · intro h i j hij
    by_contra hne
    let a := s ≫ higherInfinitesimals.ι R k
    obtain ⟨z, hz⟩ := exists_axis R k m a (higherInfinitesimals.comp_ι_pow R k s) i
    have he := (mem_range_select_iff R k f z).mp (h z) i j hij
    rw [hz, hz, ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at he
    exact hs he
  · intro hf z
    exact (mem_range_select_iff R k f z).mpr fun i j hij ↦
      congrArg (fun l ↦ z ≫ coord R k m l) (hf hij)

end CategoryTheory.higherInfinitesimalsTuple
