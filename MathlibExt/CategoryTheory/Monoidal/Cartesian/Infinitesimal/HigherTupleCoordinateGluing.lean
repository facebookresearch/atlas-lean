/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection

/-!
# Gluing higher infinitesimal tuples along a coordinate cover

Agreement on overlaps uniquely glues the carrier coordinates. The local tuple
conditions account for words entirely in either block. The remaining equations
are exactly the words meeting both exclusive parts of the cover.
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
  (R : C) [CommRingObj R] (k : ℕ) {l m n : ℕ} {T : C}
  [HasProduct (fun _ : Fin l ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin l ↦ R)] [HasTupleEqualizer[R,k,l]]
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]
  (e : Fin l ↪ Fin n) (f : Fin m ↪ Fin n)
  (a : T ⟶ higherInfinitesimalsTuple R k l) (b : T ⟶ higherInfinitesimalsTuple R k m)

local notation "x" => (fun i ↦ a ≫ coord R k l i)
local notation "y" => (fun j ↦ b ≫ coord R k m j)

/-- Glue carrier coordinates, taking the left value at a common label. Outside both
images the value is zero; a cover of the labels makes that case vacuous. -/
def gluedCoordinates : Fin n → (T ⟶ R) :=
  Function.extend e x (Function.extend f y (fun _ ↦ 0))

/-- On a cover, agreement on the overlap gives a unique glued carrier family. -/
theorem gluedCoordinates_spec
    (cover : ∀ t : Fin n, t ∈ Set.range e ∨ t ∈ Set.range f)
    (agree : ∀ i j, e i = f j → x i = y j) :
    (∀ i, gluedCoordinates R k e f a b (e i) = x i) ∧
    (∀ j, gluedCoordinates R k e f a b (f j) = y j) ∧
    ∀ z : Fin n → (T ⟶ R), (∀ i, z (e i) = x i) → (∀ j, z (f j) = y j) →
      z = gluedCoordinates R k e f a b := by
  have left (i : Fin l) : gluedCoordinates R k e f a b (e i) = x i :=
    e.injective.extend_apply _ _ _
  have right (j : Fin m) : gluedCoordinates R k e f a b (f j) = y j := by
    by_cases h : f j ∈ Set.range e
    · obtain ⟨i, hi⟩ := h
      exact (congrArg (gluedCoordinates R k e f a b) hi.symm).trans
        ((left i).trans (agree i j hi))
    · unfold gluedCoordinates
      rw [Function.extend_apply' _ _ _ h, f.injective.extend_apply]
  refine ⟨left, right, fun z hz hw ↦ funext fun t ↦ ?_⟩
  rcases cover t with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (hz i).trans (left i).symm
  · exact (hw j).trans (right j).symm


variable [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]

/-- Glue native tuples by the native coordinate lift, using the mixed words not covered
by the local equations. Words have length exactly `k+1` and may repeat labels. -/
@[no_expose]
def glueTuple
    (cover : ∀ t : Fin n, t ∈ Set.range e ∨ t ∈ Set.range f)
    (agree : ∀ i j, e i = f j → x i = y j)
    (mixed : ∀ word : Fin (k + 1) → Fin n,
      (∃ i, word i ∉ Set.range e) → (∃ j, word j ∉ Set.range f) →
      (∏ i, gluedCoordinates R k e f a b (word i)) = 0) :
    T ⟶ higherInfinitesimalsTuple R k n := by
  classical
  obtain ⟨left, right, _⟩ := gluedCoordinates_spec R k e f a b cover agree
  refine lift R k n (gluedCoordinates R k e f a b) (fun word ↦ ?_)
  by_cases he : ∃ i, word i ∉ Set.range e
  · by_cases hf : ∃ i, word i ∉ Set.range f
    · exact mixed word he hf
    · have hall : ∀ i, ∃ j, f j = word i := by
        intro i
        by_contra h
        exact hf ⟨i, h⟩
      choose pre hpre using hall
      have h (i : Fin (k + 1)) : gluedCoordinates R k e f a b (word i) = y (pre i) :=
        (congrArg (gluedCoordinates R k e f a b) (hpre i).symm).trans (right _)
      simpa only [h] using prod_coord R k m b pre
  · have hall : ∀ i, ∃ j, e j = word i := by
      intro i
      by_contra h
      exact he ⟨i, h⟩
    choose pre hpre using hall
    have h (i : Fin (k + 1)) : gluedCoordinates R k e f a b (word i) = x (pre i) :=
      (congrArg (gluedCoordinates R k e f a b) (hpre i).symm).trans (left _)
    simpa only [h] using prod_coord R k l a pre

/-- The image of the two native selection maps consists exactly of overlap-compatible
pairs satisfying the mixed-word equations on the glued carrier. The preimage is unique. -/
theorem existsUnique_tuple_restrict_iff (cover : ∀ t : Fin n, t ∈ Set.range e ∨ t ∈ Set.range f) :
    (∃! z : T ⟶ higherInfinitesimalsTuple R k n,
      z ≫ select R k e = a ∧ z ≫ select R k f = b) ↔
      (∀ i j, e i = f j → x i = y j) ∧
      (∀ word : Fin (k + 1) → Fin n,
      (∃ i, word i ∉ Set.range e) → (∃ j, word j ∉ Set.range f) →
      (∏ i, gluedCoordinates R k e f a b (word i)) = 0) := by
  have readback (z : T ⟶ higherInfinitesimalsTuple R k n)
      (hz : z ≫ select R k e = a ∧ z ≫ select R k f = b) :
      (∀ i, z ≫ coord R k n (e i) = x i) ∧ (∀ j, z ≫ coord R k n (f j) = y j) := by
    constructor
    · intro i
      change z ≫ coord R k n (e i) = a ≫ coord R k l i
      rw [← hz.1, Category.assoc, select_coord]
    · intro j
      change z ≫ coord R k n (f j) = b ≫ coord R k m j
      rw [← hz.2, Category.assoc, select_coord]
  constructor
  · rintro ⟨z, hz, _⟩
    have h := readback z hz
    have agree : ∀ i j, e i = f j → x i = y j := fun i j hij ↦
      (h.1 i).symm.trans ((congrArg (fun t ↦ z ≫ coord R k n t) hij).trans (h.2 j))
    refine ⟨agree, fun word _ _ ↦ ?_⟩
    rw [← (gluedCoordinates_spec R k e f a b cover agree).2.2
      (fun t ↦ z ≫ coord R k n t) h.1 h.2]
    exact prod_coord R k n z word
  · rintro ⟨agree, mixed⟩
    let z := glueTuple R k e f a b cover agree mixed
    obtain ⟨left, right, unique⟩ := gluedCoordinates_spec R k e f a b cover agree
    have h (t : Fin n) : z ≫ coord R k n t = gluedCoordinates R k e f a b t := by
      unfold z glueTuple
      rw [lift_coord]
    refine ⟨z, ⟨hom_ext R k l (fun i ↦ ?_), hom_ext R k m (fun j ↦ ?_)⟩, ?_⟩
    · rw [Category.assoc, select_coord, h, left]
    · rw [Category.assoc, select_coord, h, right]
    · intro w hw
      obtain ⟨hw₁, hw₂⟩ := readback w hw
      exact hom_ext R k n (fun t ↦
        (congrFun (unique (fun j ↦ w ≫ coord R k n j) hw₁ hw₂) t).trans (h t).symm)

end CategoryTheory.higherInfinitesimalsTuple
