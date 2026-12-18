/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosCoordinates

/-!
# Element readouts of the original categorical module Roos maps

Native product coordinates detect equality with independent scalar/module
universes. The original difference and every tower coefficient map have their
actual element projection formulas. These readouts do not introduce another
product, difference or cokernel model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R] (A : ℕᵒᵖ ⥤ ModuleCat.{v} R)

/-- The actual original product projections detect element equality. -/
theorem moduleRoos_eq_of_coordinates {a b : sequentialProduct (C := ModuleCat.{v} R) A}
    (h : ∀ m : ℕ, (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a =
      (Pi.π (fun m : ℕ => A.obj (op m)) m).hom b) : a = b := by
  apply (ModuleCat.mono_iff_injective
    (ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))).hom).mp inferInstance
  funext m
  change ((ModuleCat.piIsoPi (fun k : ℕ => A.obj (op k))).hom.hom a) m =
    ((ModuleCat.piIsoPi (fun k : ℕ => A.obj (op k))).hom.hom b) m
  exact (moduleRoos_product_coordinate A a m).trans
    ((h m).trans (moduleRoos_product_coordinate A b m).symm)

/-- The chosen categorical difference reads as the original identity-minus-shift equation. -/
theorem moduleRoos_difference_coordinate (a : sequentialProduct (C := ModuleCat.{v} R) A) (m : ℕ) :
    (Pi.π (fun m : ℕ => A.obj (op m)) m).hom ((sequentialDifference A).hom a) =
      (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a -
        (A.map (homOfLE (Nat.le_succ m)).op).hom
          ((Pi.π (fun m : ℕ => A.obj (op m)) (m + 1)).hom a) := by
  have h := congrArg
    (fun f : sequentialProduct A ⟶ A.obj (op m) => f.hom a)
    (sequentialDifference_π A m)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply] using h

/-- Every original tower map keeps its actual carrier-coordinate action. -/
theorem moduleRoos_productMap_coordinate {B : ℕᵒᵖ ⥤ ModuleCat.{v} R}
    (α : A ⟶ B) (a : sequentialProduct (C := ModuleCat.{v} R) A) (m : ℕ) :
    (Pi.π (fun m : ℕ => B.obj (op m)) m).hom ((sequentialProductMap α).hom a) =
      (α.app (op m)).hom ((Pi.π (fun m : ℕ => A.obj (op m)) m).hom a) := by
  have h := congrArg
    (fun f : sequentialProduct A ⟶ B.obj (op m) => f.hom a)
    (sequentialProductMap_π α m)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

end CategoryTheory.Limits
