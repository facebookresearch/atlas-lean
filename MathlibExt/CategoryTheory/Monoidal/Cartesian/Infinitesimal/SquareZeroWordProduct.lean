/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Nonempty products of square-zero coordinates

A nonempty word of labels selects a product of coordinates from an indexed product of disks.
The product has square zero and so determines a morphism to the original disk. A repeated
label makes this morphism constant zero. Concatenating two nonempty words corresponds to
applying the disk multiplication to their two outputs. There is no empty-word operation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] {I : Type w}

local notation "D" => firstOrderInfinitesimals R

/-- On the vertex of a fan of disks, multiply the coordinates selected by a nonempty word.
In particular the fan may be any supplied indexed product; only its projections are used. -/
def wordProduct (c : Fan (fun _ : I ↦ D)) (word : List I) (hne : word ≠ []) : c.pt ⟶ D :=
  firstOrderInfinitesimals.lift (word.map (fun i ↦ c.proj i ≫ ι R)).prod (by
    cases word with
    | nil => exact (hne rfl).elim
    | cons head tail =>
      rw [← List.prod_map_mul]
      simp only [List.map_cons, List.prod_cons, comp_ι_mul_comp_ι, zero_mul])

/-- Through the original disk inclusion the word morphism is the ordinary generalized-element
product, using the selected native projections. -/
@[reassoc (attr := simp)]
theorem wordProduct_ι (c : Fan (fun _ : I ↦ D)) (word : List I) (hne : word ≠ []) :
    wordProduct R c word hne ≫ ι R = (word.map (fun i ↦ c.proj i ≫ ι R)).prod :=
  lift_ι _ _

private theorem wordCoordinate_eq_zero_of_not_nodup (c : Fan (fun _ : I ↦ D))
    (word : List I) (h : ¬ word.Nodup) : (word.map (fun i ↦ c.proj i ≫ ι R)).prod = 0 := by
  induction word with
  | nil => exact (h List.nodup_nil).elim
  | cons head tail ih =>
    let f : I → (c.pt ⟶ R) := fun i ↦ c.proj i ≫ ι R
    change ((head :: tail).map f).prod = 0
    by_cases hm : head ∈ tail
    · obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp hm
      simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append]
      calc
        f head * ((before.map f).prod * (f head * (after.map f).prod)) =
            (f head * f head) * ((before.map f).prod * (after.map f).prod) := by ac_rfl
        _ = 0 := by rw [show f head * f head = 0 from comp_ι_mul_comp_ι R _, zero_mul]
    · have ht : ¬ tail.Nodup := fun hd ↦ h (hd.cons hm)
      exact (congrArg (f head * ·) (ih ht)).trans (mul_zero _)

/-- A repeated selected label makes the actual disk morphism constant zero. -/
theorem wordProduct_eq_zero_of_not_nodup (c : Fan (fun _ : I ↦ D))
    (word : List I) (hne : word ≠ []) (h : ¬ word.Nodup) :
    wordProduct R c word hne = CartesianMonoidalCategory.toUnit c.pt ≫ zero R := by
  apply firstOrderInfinitesimals.hom_ext
  rw [wordProduct_ι, toUnit_zero_ι]
  exact wordCoordinate_eq_zero_of_not_nodup R c word h

/-- To evaluate a concatenation, pair the two nonempty word morphisms and apply the native
binary disk multiplication. Both words are evaluated on the same supplied tuple. -/
theorem wordProduct_append (c : Fan (fun _ : I ↦ D)) (left right : List I)
    (hl : left ≠ []) (hr : right ≠ []) :
    wordProduct R c (left ++ right) (by simp [hl]) =
      CartesianMonoidalCategory.lift (wordProduct R c left hl) (wordProduct R c right hr) ≫
        multiply R := by
  apply firstOrderInfinitesimals.hom_ext
  simp only [wordProduct_ι, List.map_append, List.prod_append, Category.assoc, multiply_ι,
    MonObj.comp_mul, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd_assoc]

end CategoryTheory.firstOrderInfinitesimals
