/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalIndex
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne

/-!
# Literal tail coordinates of the original sequential difference

Deleting a finite prefix has the original product-coordinate selection
map. The native standard differences commute with this same map on both
products, since the tail preserves adjacent indices. Native cokernel
functoriality therefore gives the actual tail map of difference cokernels.

Every projection and quotient formula retains the original chosen
products and operators. No cofinal cokernel map or invertibility conclusion
is supplied as an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits.SequentialTailDifference

universe u v

variable (k : ℕ) {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (A : ℕᵒᵖ ⥤ C)

abbrev tail := (SequentialCofinalIndex.tail k).functor ⋙ A

def selection : sequentialProduct A ⟶ sequentialProduct (tail k A) :=
  Pi.lift (fun n : ℕ => Pi.π (fun n => A.obj (op n)) (n + k))

@[reassoc]
theorem selection_π (n : ℕ) :
    selection k A ≫ Pi.π (fun n => (tail k A).obj (op n)) n =
      Pi.π (fun n => A.obj (op n)) (n + k) :=
  Pi.lift_comp_π _ _

theorem selection_eq_map' : selection k A =
    Pi.map' (fun n : ℕ => n + k) (fun _ => 𝟙 _) := by
  apply Pi.hom_ext
  intro n
  simp only [selection_π, Pi.map'_comp_π, Category.comp_id]

/-- The same original selection map intertwines both actual products
of the standard difference. -/
@[reassoc]
theorem difference_selection :
    sequentialDifference A ≫ selection k A = selection k A ≫ sequentialDifference (tail k A) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, selection_π, sequentialDifference_π,
    Category.assoc, sequentialDifference_π, Preadditive.comp_sub]
  simp only [Category.assoc, selection_π]
  simp only [tail, SequentialCofinalIndex.functor, SequentialCofinalIndex.tail,
    Functor.comp_map, Functor.op_map, Monotone.functor, Nat.add_right_comm]

@[reassoc]
theorem selection_naturality {B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    sequentialProductMap f ≫ selection k B =
      selection k A ≫ sequentialProductMap (Functor.whiskerLeft (SequentialCofinalIndex.tail k).functor f) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, selection_π, sequentialProductMap_π,
    Category.assoc, sequentialProductMap_π, selection_π_assoc]
  rfl

section Cokernels

variable [HasCokernels C]

def limOneMap : sequentialLimOne A ⟶ sequentialLimOne (tail k A) :=
  cokernel.map (sequentialDifference A) (sequentialDifference (tail k A))
    (selection k A) (selection k A) (difference_selection k A)

@[reassoc]
theorem limOneMap_projection :
    sequentialLimOneπ A ≫ limOneMap k A = selection k A ≫ sequentialLimOneπ (tail k A) := by
  simp only [limOneMap, sequentialLimOneπ, cokernel.map, cokernel.π_desc]

end Cokernels

end CategoryTheory.Limits.SequentialTailDifference
