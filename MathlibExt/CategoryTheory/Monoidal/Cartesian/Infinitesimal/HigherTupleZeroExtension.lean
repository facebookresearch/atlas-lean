/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection

/-!
# Zero extension of higher infinitesimal tuples

An injection of labels extends a fixed-order tuple by zero outside its image.
A word either contains an omitted label, making its product zero, or comes from
an original word, whose product is zero by the tuple equations. Selection along
the injection retracts this extension. Its image at each stage is exactly the
locus where all omitted coordinates vanish.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {m n : ℕ}
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]
  (e : Fin m ↪ Fin n)

/-- Extend a tuple by the zero coordinate at each label outside the injection's image. -/
@[no_expose]
def zeroExtend : higherInfinitesimalsTuple R k m ⟶ higherInfinitesimalsTuple R k n := by
  let x := coord R k m
  let y := Function.extend e x (fun _ ↦ 0)
  refine lift R k n y (fun word ↦ ?_)
  classical
  by_cases h : ∀ j, ∃ i, e i = word j
  · choose preimage hpreimage using h
    have hy (j : Fin (k + 1)) : y (word j) = x (preimage j) := by
      rw [← hpreimage j]
      exact e.injective.extend_apply x _ _
    simp only [hy]
    simpa only [Category.id_comp] using
      prod_coord R k m (𝟙 (higherInfinitesimalsTuple R k m)) preimage
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Function.extend_apply' x _ _ (fun ⟨i, hi⟩ ↦ hj i hi))

/-- At an included label the extension has the original coordinate. -/
@[reassoc]
theorem zeroExtend_coord_image (i : Fin m) :
    zeroExtend R k e ≫ coord R k n (e i) = coord R k m i := by
  unfold zeroExtend
  rw [lift_coord]
  exact e.injective.extend_apply _ _ _

/-- At an omitted label the extension has zero coordinate. -/
@[reassoc]
theorem zeroExtend_coord_omitted (j : Fin n) (hj : j ∉ Set.range e) :
    zeroExtend R k e ≫ coord R k n j = 0 := by
  unfold zeroExtend
  rw [lift_coord]
  exact Function.extend_apply' _ _ _ hj

/-- The actual coordinate selection along the injection retracts zero extension. -/
theorem zeroExtend_select : zeroExtend R k e ≫ select R k e =
    𝟙 (higherInfinitesimalsTuple R k m) :=
  hom_ext R k m (fun i ↦ by simp only [Category.assoc, select_coord,
    zeroExtend_coord_image, Category.id_comp])

/-- A generalized tuple lies in the range of postcomposition with zero extension exactly
when its omitted coordinates vanish. The preimage is its native selected tuple. -/
theorem mem_range_zeroExtend_iff {T : C} (z : T ⟶ higherInfinitesimalsTuple R k n) :
    (∃ x : T ⟶ higherInfinitesimalsTuple R k m, x ≫ zeroExtend R k e = z) ↔
      ∀ j : Fin n, j ∉ Set.range e → z ≫ coord R k n j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ j hj
    rw [Category.assoc, zeroExtend_coord_omitted R k e j hj, AddMonObj.comp_zero]
  · intro hz
    refine ⟨z ≫ select R k e, hom_ext R k n (fun j ↦ ?_)⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp only [Category.assoc, zeroExtend_coord_image, select_coord]
    · rw [Category.assoc, zeroExtend_coord_omitted R k e j hj, AddMonObj.comp_zero, hz j hj]

end CategoryTheory.higherInfinitesimalsTuple
