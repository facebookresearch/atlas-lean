/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.IntegerProductTail
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.EqToHom

/-!
# Native product comparisons on integer-indexed tails

An additive functor maps the chosen product of an integer tail to the
product of the mapped factors by the native `piComparison`. Its integer
coordinates are the images of the original coordinates, including the
zero coordinates below the cutoff. The comparison commutes with the
original zero-prepending maps and with arbitrary family morphisms.

These are comparison morphisms; countable-product preservation is not
needed for their construction or their characteristic equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (H : C ⥤ D) [H.Additive] (A : ℤ → C)

local notation "HA" => fun s : ℤ => H.obj (A s)
local notation "cmp" p => piComparison H (fun m : ℕ => A (p + (m : ℤ)))

/-- The native product comparison maps every original integer-tail coordinate. -/
@[reassoc]
theorem integerProductTail_piComparison_coordinate (p s : ℤ) :
    cmp p ≫ integerProductTailCoordinate HA p s =
      H.map (integerProductTailCoordinate A p s) := by
  by_cases hps : p ≤ s
  · simp only [integerProductTailCoordinate, dif_pos hps, Category.assoc,
      piComparison_comp_π, Functor.map_comp, eqToHom_map]
  · have hz : H.map (0 : integerProductTail A p ⟶ A s) = 0 :=
      (H.mapAddHom : (integerProductTail A p ⟶ A s) →+
        (H.obj (integerProductTail A p) ⟶ H.obj (A s))).map_zero
    simp only [integerProductTailCoordinate, dif_neg hps, comp_zero, hz]

/-- The native comparison commutes with the original zero-prepending cutoff maps. -/
theorem integerProductTail_piComparison_cutoff (p q : ℤ) (hpq : p ≤ q) :
    H.map (integerProductTailMap A p q hpq) ≫ cmp p =
      cmp q ≫ integerProductTailMap HA p q hpq := by
  apply integerProductTail_hom_ext
  intro s
  simp only [Category.assoc]
  rw [integerProductTail_piComparison_coordinate, ← H.map_comp,
    integerProductTailMap_coordinate, integerProductTailMap_coordinate,
    integerProductTail_piComparison_coordinate]

variable {A} {B : ℤ → C}

/-- Family morphisms commute with the native comparison on each integer tail. -/
theorem integerProductTail_piComparison_coefficient (α : ∀ s, A s ⟶ B s) (p : ℤ) :
    H.map (integerProductTailCoefficientMap α p) ≫
        piComparison H (fun m : ℕ => B (p + (m : ℤ))) =
      cmp p ≫ integerProductTailCoefficientMap (fun s => H.map (α s)) p := by
  apply integerProductTail_hom_ext
  intro s
  simp only [Category.assoc]
  calc
    H.map (integerProductTailCoefficientMap α p) ≫
        piComparison H (fun m : ℕ => B (p + (m : ℤ))) ≫
          integerProductTailCoordinate (fun s => H.obj (B s)) p s =
        H.map (integerProductTailCoefficientMap α p) ≫
          H.map (integerProductTailCoordinate B p s) := by
      rw [integerProductTail_piComparison_coordinate]
    _ = H.map (integerProductTailCoordinate A p s ≫ α s) := by
      rw [← H.map_comp, integerProductTailCoefficientMap_coordinate]
    _ = H.map (integerProductTailCoordinate A p s) ≫ H.map (α s) :=
      H.map_comp _ _
    _ = cmp p ≫ integerProductTailCoordinate HA p s ≫ H.map (α s) := by
      rw [← Category.assoc, integerProductTail_piComparison_coordinate]
    _ = cmp p ≫ integerProductTailCoefficientMap (fun s => H.map (α s)) p ≫
        integerProductTailCoordinate (fun s => H.obj (B s)) p s := by
      rw [integerProductTailCoefficientMap_coordinate]

variable (A) {H} {J : C ⥤ D} [J.Additive]

/-- A functor transformation preserves the same original tail-coordinate comparison. -/
theorem integerProductTail_piComparison_transformation (τ : H ⟶ J) (p : ℤ) :
    τ.app (integerProductTail A p) ≫
        piComparison J (fun m : ℕ => A (p + (m : ℤ))) =
      cmp p ≫ integerProductTailCoefficientMap (fun s => τ.app (A s)) p := by
  apply integerProductTail_hom_ext
  intro s
  simp only [Category.assoc]
  calc
    τ.app (integerProductTail A p) ≫
        piComparison J (fun m : ℕ => A (p + (m : ℤ))) ≫
          integerProductTailCoordinate (fun s => J.obj (A s)) p s =
        τ.app (integerProductTail A p) ≫ J.map (integerProductTailCoordinate A p s) := by
      rw [integerProductTail_piComparison_coordinate]
    _ = H.map (integerProductTailCoordinate A p s) ≫ τ.app (A s) :=
      (τ.naturality (integerProductTailCoordinate A p s)).symm
    _ = cmp p ≫ integerProductTailCoordinate HA p s ≫ τ.app (A s) := by
      rw [← Category.assoc, integerProductTail_piComparison_coordinate]
    _ = cmp p ≫ integerProductTailCoefficientMap (fun s => τ.app (A s)) p ≫
        integerProductTailCoordinate (fun s => J.obj (A s)) p s := by
      rw [integerProductTailCoefficientMap_coordinate]

end CategoryTheory.Limits
