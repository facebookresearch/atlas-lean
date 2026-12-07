/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleZeroExtension

/-!
# Intersection of coordinate projections on higher infinitesimal tuples

At fixed order, selection followed by zero extension keeps precisely the coordinates
in the image of the label embedding. These endomorphisms commute, and their composite
is the endomorphism for the intersection, for any enumeration of that intersection.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Set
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
  (R : C) [CommRingObj R] (k : ℕ) {n m l r : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTupleEqualizer[R,k,n]]
  [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTupleEqualizer[R,k,m]]

/-- Retain the coordinates in the image of `e` by native selection and zero extension. -/
def coordinateProjection (e : Fin m ↪ Fin n) :
    higherInfinitesimalsTuple R k n ⟶ higherInfinitesimalsTuple R k n :=
  select R k e ≫ zeroExtend R k e

/-- The projection preserves included coordinates and sends the rest to zero. -/
theorem coordinateProjection_coord (e : Fin m ↪ Fin n) (j : Fin n)
    [Decidable (j ∈ range e)] :
    coordinateProjection R k e ≫ coord R k n j =
      if j ∈ range e then coord R k n j else 0 := by
  by_cases hj : j ∈ range e
  · rw [ite_eq_left hj]
    obtain ⟨i, rfl⟩ := hj
    simp only [coordinateProjection, Category.assoc, zeroExtend_coord_image, select_coord]
  · rw [ite_eq_right hj, coordinateProjection, Category.assoc, zeroExtend_coord_omitted R k e j hj,
      AddMonObj.comp_zero]

/-- Enumerate the intersection of two images via its finite subtype and its inclusion.
The source index type is empty when the two ranges are disjoint. -/
def intersectionEmbedding (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n)
    [Fintype ↥(range e ∩ range f)] : Fin (Fintype.card ↥(range e ∩ range f)) ↪ Fin n :=
  (Fintype.equivFin ↥(range e ∩ range f)).symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- The native finite-subtype inclusion has the prescribed intersection as its image. -/
theorem range_intersectionEmbedding (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n)
    [Fintype ↥(range e ∩ range f)] : range (intersectionEmbedding e f) = range e ∩ range f := by
  ext j
  constructor
  · rintro ⟨i, rfl⟩
    exact ((Fintype.equivFin ↥(range e ∩ range f)).symm i).property
  · intro hj
    refine ⟨Fintype.equivFin ↥(range e ∩ range f) ⟨j, hj⟩, ?_⟩
    exact congrArg Subtype.val ((Fintype.equivFin ↥(range e ∩ range f)).symm_apply_apply ⟨j, hj⟩)

variable [HasProduct (fun _ : Fin l ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin l ↦ R)] [HasTupleEqualizer[R,k,l]]

/-- Coordinate projections of fixed-order tuples commute. -/
theorem coordinateProjection_comm (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n) :
    coordinateProjection R k e ≫ coordinateProjection R k f =
      coordinateProjection R k f ≫ coordinateProjection R k e := by
  classical
  apply hom_ext R k n
  intro j
  by_cases he : j ∈ range e <;> by_cases hf : j ∈ range f <;>
    simp only [Category.assoc, coordinateProjection_coord, he, hf, ite_true, ite_false,
      AddMonObj.comp_zero]

variable [HasProduct (fun _ : Fin r ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin r ↦ R)] [HasTupleEqualizer[R,k,r]]

/-- The composite is the actual coordinate projection for any embedding `g` enumerating
the intersection, including `intersectionEmbedding` when its tuple limits are supplied. -/
theorem coordinateProjection_inter (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n) (g : Fin r ↪ Fin n)
    (hg : range g = range e ∩ range f) :
    coordinateProjection R k e ≫ coordinateProjection R k f = coordinateProjection R k g := by
  classical
  apply hom_ext R k n
  intro j
  have h : j ∈ range g ↔ j ∈ range e ∧ j ∈ range f := by rw [hg]; rfl
  by_cases he : j ∈ range e <;> by_cases hf : j ∈ range f <;>
    simp only [Category.assoc, coordinateProjection_coord, h, he, hf, true_and, false_and,
      ite_true, ite_false, AddMonObj.comp_zero]

/-- At every stage, the common fixed tuples are exactly the image of zero extension
from the intersection. -/
theorem fixed_coordinateProjection_inter_iff {T : C} (e : Fin m ↪ Fin n) (f : Fin l ↪ Fin n)
    (g : Fin r ↪ Fin n) (hg : range g = range e ∩ range f)
    (z : T ⟶ higherInfinitesimalsTuple R k n) :
    (z ≫ coordinateProjection R k e = z ∧ z ≫ coordinateProjection R k f = z) ↔
      ∃ x : T ⟶ higherInfinitesimalsTuple R k r, x ≫ zeroExtend R k g = z := by
  classical
  constructor
  · rintro ⟨he, hf⟩
    refine ⟨z ≫ select R k g, ?_⟩
    rw [Category.assoc, ← coordinateProjection, ← coordinateProjection_inter R k e f g hg,
      ← Category.assoc, he, hf]
  · intro hr
    have hz := (mem_range_zeroExtend_iff R k g z).1 hr
    constructor
    · apply hom_ext R k n
      intro j
      by_cases hj : j ∈ range e
      · simp only [Category.assoc, coordinateProjection_coord, hj, ite_true]
      · have hj' : j ∉ range g := fun h ↦ hj (show j ∈ range e ∩ range f from hg ▸ h).1
        simp only [Category.assoc, coordinateProjection_coord, hj, ite_false,
          AddMonObj.comp_zero, hz j hj']
    · apply hom_ext R k n
      intro j
      by_cases hj : j ∈ range f
      · simp only [Category.assoc, coordinateProjection_coord, hj, ite_true]
      · have hj' : j ∉ range g := fun h ↦ hj (show j ∈ range e ∩ range f from hg ▸ h).2
        simp only [Category.assoc, coordinateProjection_coord, hj, ite_false,
          AddMonObj.comp_zero, hz j hj']

end CategoryTheory.higherInfinitesimalsTuple
