/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialConstantDifference
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Constant-row primitives and their actual source-product lifting obstruction

For a tower map to a constant row, negative finite prefix sums solve the
row's original identity-minus-shift equation. The cokernel of the product
row map together with the constant-difference kernel measures whether that
primitive lifts, up to a compatible row, to the original source product.
For a projective source this is equivalent to a product correction whose
remaining original defect is killed by the row map. The remaining defect
is retained in the actual kernel of that product map; it need not vanish.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Preadditive

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {S : ℕᵒᵖ ⥤ C} {B : C} (h : S ⟶ (Functor.const ℕᵒᵖ).obj B)
    {P : C} (z : P ⟶ sequentialProduct S)

local notation "CB" => Functor.obj (Functor.const ℕᵒᵖ) B

/-- Negative finite sums solve the actual row-read defect in the constant product. -/
def sequentialConstantRowPrimitive : P ⟶ sequentialProduct CB :=
  z ≫ sequentialProductMap h ≫ sequentialConstantDifferenceSection B

/-- This is a genuine primitive for the original constant-row difference. -/
@[reassoc]
theorem sequentialConstantRowPrimitive_difference :
    sequentialConstantRowPrimitive h z ≫ sequentialDifference CB =
      z ≫ sequentialProductMap h := by
  rw [sequentialConstantRowPrimitive, Category.assoc, Category.assoc,
    sequentialDifference_const, sequentialConstantDifferenceSection_comp, Category.comp_id]

/-- The literal row primitive retains its negative finite endpoint sums. -/
@[reassoc]
theorem sequentialConstantRowPrimitive_π (k : ℕ) :
    sequentialConstantRowPrimitive h z ≫ Pi.π (fun _ : ℕ => B) k =
      -∑ j : Fin k, z ≫ sequentialProductMap h ≫ Pi.π (fun _ : ℕ => B) j.val := by
  simp only [sequentialConstantRowPrimitive, Category.assoc,
    sequentialConstantDifferenceSection_π, comp_neg, comp_sum]

/-- Original source-product rows and genuinely compatible constant rows are both allowed. -/
def sequentialConstantRowAugmentedMap :
    sequentialProduct S ⊞ kernel (sequentialDifference CB) ⟶ sequentialProduct CB :=
  biprod.desc (sequentialProductMap h) (kernel.ι (sequentialDifference CB))

/-- The compatible row summand is killed by the original constant difference. -/
@[reassoc]
theorem sequentialConstantRowAugmentedMap_difference :
    sequentialConstantRowAugmentedMap h ≫ sequentialDifference CB =
      biprod.fst ≫ sequentialProductMap h ≫ sequentialDifference CB := by
  apply biprod.hom_ext'
  · simp only [sequentialConstantRowAugmentedMap, ← Category.assoc,
      biprod.inl_desc, biprod.inl_fst, Category.id_comp]
  · simp only [sequentialConstantRowAugmentedMap, ← Category.assoc,
      biprod.inr_desc, kernel.condition, biprod.inr_fst, CategoryTheory.Limits.zero_comp]

/-- This native cokernel records the actual source-product lifting obstruction for the row. -/
def sequentialConstantRowObstruction : P ⟶ cokernel (sequentialConstantRowAugmentedMap h) :=
  sequentialConstantRowPrimitive h z ≫ cokernel.π (sequentialConstantRowAugmentedMap h)

section Projective

variable [Projective P]

/-- Vanishing of the specified cokernel class constructs its native projective preimage. -/
def sequentialConstantRowLift
    (hz : sequentialConstantRowObstruction h z = 0) :
    P ⟶ sequentialProduct S ⊞ kernel (sequentialDifference CB) :=
  (ShortComplex.cokernelSequence_exact (sequentialConstantRowAugmentedMap h)).liftFromProjective
    (sequentialConstantRowPrimitive h z)
    (by exact hz : sequentialConstantRowPrimitive h z ≫
      cokernel.π (sequentialConstantRowAugmentedMap h) = 0)

/-- The constructed preimage preserves the exact original row primitive. -/
@[reassoc]
theorem sequentialConstantRowLift_comp
    (hz : sequentialConstantRowObstruction h z = 0) :
    sequentialConstantRowLift h z hz ≫ sequentialConstantRowAugmentedMap h =
      sequentialConstantRowPrimitive h z :=
  (ShortComplex.cokernelSequence_exact (sequentialConstantRowAugmentedMap h)).liftFromProjective_comp
    _ _

/-- Retain the original source-product component of the actual projective preimage. -/
def sequentialConstantRowCorrection
    (hz : sequentialConstantRowObstruction h z = 0) : P ⟶ sequentialProduct S :=
  sequentialConstantRowLift h z hz ≫ biprod.fst

/-- The correction puts the remaining original defect in the product-row kernel. -/
theorem sequentialConstantRowCorrection_effect
    (hz : sequentialConstantRowObstruction h z = 0) :
    (z - sequentialConstantRowCorrection h z hz ≫ sequentialDifference S) ≫
        sequentialProductMap h = 0 := by
  have hd := congrArg (fun f => f ≫ sequentialDifference CB)
    (sequentialConstantRowLift_comp h z hz)
  rw [Category.assoc, sequentialConstantRowAugmentedMap_difference,
    sequentialConstantRowPrimitive_difference] at hd
  rw [sub_comp, Category.assoc, ← sequentialDifference_naturality]
  change z ≫ sequentialProductMap h -
    sequentialConstantRowLift h z hz ≫ biprod.fst ≫ sequentialProductMap h ≫
      sequentialDifference CB = 0
  rw [hd, sub_self]

/-- The unrepaired part is retained in the actual product-row kernel. -/
def sequentialConstantRowReducedDefect
    (hz : sequentialConstantRowObstruction h z = 0) :
    P ⟶ kernel (sequentialProductMap h) :=
  kernel.lift (sequentialProductMap h)
    (z - sequentialConstantRowCorrection h z hz ≫ sequentialDifference S)
    (sequentialConstantRowCorrection_effect h z hz)

/-- Its original kernel inclusion is exactly the unrepaired original Difference defect. -/
@[reassoc]
theorem sequentialConstantRowReducedDefect_ι
    (hz : sequentialConstantRowObstruction h z = 0) :
    sequentialConstantRowReducedDefect h z hz ≫ kernel.ι (sequentialProductMap h) =
      z - sequentialConstantRowCorrection h z hz ≫ sequentialDifference S :=
  kernel.lift_ι _ _ _

/-- The cokernel class vanishes exactly when an original-product correction removes the row. -/
theorem sequentialConstantRowObstruction_eq_zero_iff :
    sequentialConstantRowObstruction h z = 0 ↔
      ∃ u : P ⟶ sequentialProduct S,
        (z - u ≫ sequentialDifference S) ≫ sequentialProductMap h = 0 := by
  constructor
  · intro hz
    exact ⟨sequentialConstantRowCorrection h z hz, sequentialConstantRowCorrection_effect h z hz⟩
  · rintro ⟨u, hu⟩
    let v := sequentialConstantRowPrimitive h z
    have he : u ≫ sequentialProductMap h ≫ sequentialDifference CB =
        z ≫ sequentialProductMap h := by
      rw [sub_comp, Category.assoc, ← sequentialDifference_naturality] at hu
      exact (sub_eq_zero.mp hu).symm
    have hw : (u ≫ sequentialProductMap h - v) ≫ sequentialDifference CB = 0 := by
      rw [sub_comp, Category.assoc, he, sequentialConstantRowPrimitive_difference, sub_self]
    let a := kernel.lift (sequentialDifference CB) (u ≫ sequentialProductMap h - v) hw
    have ha : a ≫ kernel.ι (sequentialDifference CB) =
        u ≫ sequentialProductMap h - v := kernel.lift_ι _ _ _
    have hf : biprod.lift u (-a) ≫ sequentialConstantRowAugmentedMap h = v := by
      rw [sequentialConstantRowAugmentedMap, biprod.lift_desc, neg_comp, ha]
      abel
    change v ≫ cokernel.π (sequentialConstantRowAugmentedMap h) = 0
    rw [← hf, Category.assoc, cokernel.condition, comp_zero]

/-- A full original product primitive necessarily kills this particular row obstruction. -/
theorem sequentialConstantRowObstruction_eq_zero_of_primitive
    (u : P ⟶ sequentialProduct S) (hu : u ≫ sequentialDifference S = z) :
    sequentialConstantRowObstruction h z = 0 :=
  (sequentialConstantRowObstruction_eq_zero_iff h z).2 ⟨u, by rw [hu, sub_self, zero_comp]⟩

end Projective

end CategoryTheory.Limits
