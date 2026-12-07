/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The image of coordinate selection on higher tuples

A tuple is in the image of selection when its coordinates agree on every fiber of the
label map. To lift a tuple, choose one representative on each hit label and put zero
on the unhit labels. Each word either comes from a word in the given tuple or contains
a zero factor.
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
  (R : C) [CommRingObj R] (k : ℕ) {m n : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]

/-- A target generalized point lies in the image of native coordinate selection exactly
when its coordinates are constant on the fibers of the label map. -/
theorem mem_range_select_iff {T : C} (f : Fin m → Fin n)
    (z : T ⟶ higherInfinitesimalsTuple R k m) :
    z ∈ Set.range (fun x : T ⟶ higherInfinitesimalsTuple R k n ↦ x ≫ select R k f) ↔
      ∀ i j : Fin m, f i = f j → z ≫ coord R k m i = z ≫ coord R k m j := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ i j h
    simp only [Category.assoc, select_coord, h]
  · intro hz
    let a (j : Fin n) : T ⟶ R := if h : ∃ i, f i = j then z ≫ coord R k m h.choose else 0
    have ha (i : Fin m) : a (f i) = z ≫ coord R k m i := by
      have hit : ∃ j, f j = f i := ⟨i, rfl⟩
      change (if h : ∃ j, f j = f i then z ≫ coord R k m h.choose else 0) = _
      rw [dite_eq_left hit]
      exact hz hit.choose i hit.choose_spec
    have words (w : Fin (k + 1) → Fin n) : (∏ l, a (w l)) = 0 := by
      by_cases hw : ∀ l, ∃ i, f i = w l
      · let v : Fin (k + 1) → Fin m := fun l ↦ (hw l).choose
        calc
          (∏ l, a (w l)) = ∏ l, z ≫ coord R k m (v l) := by
            apply Finset.prod_congr rfl
            intro l _
            rw [← (hw l).choose_spec]
            exact ha (v l)
          _ = 0 := prod_coord R k m z v
      · obtain ⟨l, hl⟩ := not_forall.mp hw
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        change (if h : ∃ i, f i = w l then z ≫ coord R k m h.choose else 0) = 0
        rw [dite_eq_right hl]
    refine ⟨lift R k n a words, ?_⟩
    apply higherInfinitesimalsTuple.hom_ext R k m
    intro i
    change (lift R k n a words ≫ select R k f) ≫ coord R k m i = _
    rw [Category.assoc, select_coord, lift_coord, ha]

end CategoryTheory.higherInfinitesimalsTuple
