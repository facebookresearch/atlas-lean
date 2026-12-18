/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne

/-!
# The original identity-minus-shift difference on a constant product

Negative finite prefix sums give an explicit section of the original
identity-minus-shift map on the countable product of a constant object.
No exactness of an inverse limit is assumed. This supplies the constant
kernel input to a derived-limit quotient-lifting argument.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
    (B : C) [HasProduct (fun _ : ℕ => B)]

local notation "P" => ∏ᶜ (fun _ : ℕ => B)

/-- The original constant difference is solved by negative finite sums of product coordinates. -/
def sequentialConstantDifferenceSection : P ⟶ P :=
  Pi.lift (fun n => -∑ k : Fin n, Pi.π (fun _ : ℕ => B) k.val)

/-- Every component of the section retains its original finite prefix sum. -/
@[reassoc]
theorem sequentialConstantDifferenceSection_π (n : ℕ) :
    sequentialConstantDifferenceSection B ≫ Pi.π (fun _ : ℕ => B) n =
      -∑ k : Fin n, Pi.π (fun _ : ℕ => B) k.val :=
  Pi.lift_comp_π _ _

/-- The same finite sums split the literal original identity-minus-shift map. -/
theorem sequentialConstantDifferenceSection_comp :
    sequentialConstantDifferenceSection B ≫
        (𝟙 P - Pi.lift (fun n => Pi.π (fun _ : ℕ => B) (n + 1))) = 𝟙 P := by
  apply Pi.hom_ext
  intro n
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.comp_id,
    Category.id_comp, Pi.lift_comp_π, sequentialConstantDifferenceSection_π]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  abel

/-- The original constant difference is epi by its computed section. -/
theorem sequentialConstantDifference_epi :
    Epi (𝟙 P - Pi.lift (fun n => Pi.π (fun _ : ℕ => B) (n + 1))) := by
  constructor
  intro Z f g h
  have h' := congrArg (fun a => sequentialConstantDifferenceSection B ≫ a) h
  simpa only [← Category.assoc, sequentialConstantDifferenceSection_comp, Category.id_comp]
    using h'

section NativeDifference

variable [HasCountableProducts C]

/-- The actual public sequential difference is the SAME literal constant identity-minus-shift. -/
theorem sequentialDifference_const :
    sequentialDifference ((Functor.const ℕᵒᵖ).obj B) =
      𝟙 P - Pi.lift (fun n => Pi.π (fun _ : ℕ => B) (n + 1)) := by
  apply Pi.hom_ext
  intro n
  rw [sequentialDifference_π]
  change Pi.π (fun _ : ℕ => B) n - Pi.π (fun _ : ℕ => B) (n + 1) ≫ 𝟙 B =
    (𝟙 P - Pi.lift (fun k => Pi.π (fun _ : ℕ => B) (k + 1))) ≫
      Pi.π (fun _ : ℕ => B) n
  simp only [Category.comp_id, Preadditive.sub_comp, Category.id_comp, Pi.lift_comp_π]

/-- The actual public constant-tower sequential difference is epi by the computed section. -/
theorem sequentialDifference_const_epi :
    Epi (sequentialDifference ((Functor.const ℕᵒᵖ).obj B)) := by
  rw [sequentialDifference_const]
  exact sequentialConstantDifference_epi B

variable [HasCokernels C]

/-- The actual public constant-tower lim-one object vanishes; no vanishing input is used. -/
theorem sequentialLimOne_const_isZero :
    IsZero (sequentialLimOne ((Functor.const ℕᵒᵖ).obj B)) := by
  haveI := sequentialDifference_const_epi B
  exact isZero_sequentialLimOne_of_epi _

end NativeDifference

end CategoryTheory.Limits
