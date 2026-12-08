/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonAugmentationKernel
public import MathlibExt.CategoryTheory.Monoidal.HopfSkewPrimitiveAntipode

/-!
# The antipode on the canonical primitive kernel

For the actual Hopf unit, the retained primitive kernel has zero counit.
Substitution into the native convolution identity proves that the ambient
antipode acts as minus the identity on this kernel. Its restriction is
therefore involutive, without a commutativity or cocommutativity assumption
on the original Hopf object.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj MonObj HopfObj

universe u v

namespace CategoryTheory.HopfObj.Primitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [HasKernels C] {A B : C} [HopfObj A] [HopfObj B]

/-- Inclusion of the retained canonical primitive kernel for the actual Hopf unit. -/
def ι (A : C) [HopfObj A] : ComonObj.primitives A η[A] ⟶ A :=
  kernel.ι (ComonObj.primitiveEquation A η[A])

private theorem ι_comul :
    ι A ≫ Δ[A] = ι A ≫ ComonObj.SkewPrimitives.rightInsertion η[A] +
      ι A ≫ ComonObj.SkewPrimitives.leftInsertion η[A] :=
  (ComonObj.SkewPrimitives.condition_iff η[A] η[A] (ι A)).mp
    (kernel.condition (ComonObj.primitiveEquation A η[A]))

/-- Counit vanishing on the primitive kernel is proved from the primitive equation. -/
@[reassoc (attr := simp)]
theorem ι_counit : ι A ≫ ε[A] = 0 :=
  ComonObj.SkewPrimitives.counit_eq_zero η[A] η[A]
    (BimonObj.one_counit A) (BimonObj.one_counit A)
    (ι A) (kernel.condition (ComonObj.primitiveEquation A η[A]))

private theorem rightInsertion_antipode :
    ComonObj.SkewPrimitives.rightInsertion η[A] ≫ 𝒮[A] ▷ A ≫ μ[A] = 𝒮[A] := by
  rw [ComonObj.SkewPrimitives.rightInsertion, id_tensorHom, Category.assoc,
    ← tensorHom_def'_assoc, tensorHom_def_assoc,
    ← rightUnitor_inv_naturality_assoc, MonObj.mul_one]
  simp

private theorem leftInsertion_antipode :
    ComonObj.SkewPrimitives.leftInsertion η[A] ≫ 𝒮[A] ▷ A ≫ μ[A] = 𝟙 A := by
  calc
    _ = (λ_ A).inv ≫ ((η[A] ≫ 𝒮[A]) ▷ A) ≫ μ[A] := by
      simp only [ComonObj.SkewPrimitives.leftInsertion, tensorHom_id,
        comp_whiskerRight, Category.assoc]
    _ = 𝟙 A := by rw [HopfObj.one_antipode]; simp [MonObj.one_mul]

/-- The native convolution law forces the ambient antipode to negate primitive inclusion. -/
@[reassoc]
theorem ι_antipode : ι A ≫ 𝒮[A] = -ι A := by
  have h := congrArg (fun k : ComonObj.primitives A η[A] ⟶ A ⊗ A => k ≫ 𝒮[A] ▷ A ≫ μ[A])
    (ι_comul (A := A))
  simp only [Category.assoc, HopfObj.antipode_left, Preadditive.add_comp,
    rightInsertion_antipode, leftInsertion_antipode, Category.comp_id] at h
  have hs : ι A ≫ 𝒮[A] + ι A = 0 := by
    simpa only [← Category.assoc, ι_counit, zero_comp] using h.symm
  calc
    ι A ≫ 𝒮[A] = (ι A ≫ 𝒮[A] + ι A) - ι A := by abel
    _ = -ι A := by rw [hs]; simp

/-- The actual ambient antipode descends to the canonical primitive kernel. -/
def antipode (A : C) [HopfObj A] : ComonObj.primitives A η[A] ⟶ ComonObj.primitives A η[A] :=
  kernel.lift _ (ι A ≫ 𝒮[A]) (by
    rw [ι_antipode, Preadditive.neg_comp]
    simp only [ι, kernel.condition, neg_zero])

/-- Primitive antipode restriction retains the actual ambient antipode. -/
@[reassoc (attr := simp)]
theorem antipode_ι : antipode A ≫ ι A = ι A ≫ 𝒮[A] := kernel.lift_ι _ _ _

/-- The restricted antipode is exactly minus the identity. -/
theorem antipode_eq_neg_id : antipode A = -𝟙 (ComonObj.primitives A η[A]) := by
  apply (cancel_mono (kernel.ι (ComonObj.primitiveEquation A η[A]))).mp
  change antipode A ≫ ι A = (-𝟙 (ComonObj.primitives A η[A])) ≫ ι A
  simp only [antipode_ι, ι_antipode, Preadditive.neg_comp, Category.id_comp]

/-- Primitive antipode involutivity does not require an involutive ambient antipode. -/
@[simp]
theorem antipode_antipode : antipode A ≫ antipode A = 𝟙 (ComonObj.primitives A η[A]) := by
  simp [antipode_eq_neg_id, Preadditive.neg_comp, Preadditive.comp_neg]

/-- The restriction commutes with the canonical primitive map of every native Hopf morphism. -/
@[reassoc]
theorem antipode_naturality (f : A ⟶ B) [IsBimonHom f] :
    ComonObj.primitivesMap η[A] η[B] f (IsMonHom.one_hom f) ≫ antipode B =
      antipode A ≫ ComonObj.primitivesMap η[A] η[B] f (IsMonHom.one_hom f) := by
  simp [antipode_eq_neg_id, Preadditive.neg_comp, Preadditive.comp_neg]

end CategoryTheory.HopfObj.Primitives
