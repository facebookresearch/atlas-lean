/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatIndexed

/-! # Changing the enumeration of concatenated higher tuples -/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] {B : Type w} [Fintype B] (k n : B → ℕ)
  [∀ b, HasProduct (fun _ : Fin (n b) ↦ R)]
  [∀ b, HasProduct (fun _ : Fin (k b + 1) → Fin (n b) ↦ R)]
  [∀ b, HasTupleEqualizer[R,k b,n b]]
  [HasProduct (fun b ↦ higherInfinitesimalsTuple R (k b) (n b))]
  {N M : ℕ} [HasProduct (fun _ : Fin N ↦ R)] [HasProduct (fun _ : Fin M ↦ R)]
  [HasProduct (fun _ : Fin ((∑ b, k b) + 1) → Fin N ↦ R)]
  [HasProduct (fun _ : Fin ((∑ b, k b) + 1) → Fin M ↦ R)]
  [HasTupleEqualizer[R,(∑ b, k b),N]] [HasTupleEqualizer[R,(∑ b, k b),M]]

/-- Changing the enumeration of the same block labels is the native selection along the
bijection from each new label to its position in the old enumeration. -/
@[reassoc]
theorem concatIndexed_select_enumeration
    (e : (Σ b, Fin (n b)) ≃ Fin N) (e' : (Σ b, Fin (n b)) ≃ Fin M) :
    concatIndexed R k n e ≫ select R (∑ b, k b) (fun i ↦ e (e'.symm i)) =
      concatIndexed R k n e' := by
  apply hom_ext R (∑ b, k b) M
  intro i
  obtain ⟨⟨b, j⟩, rfl⟩ := e'.surjective i
  simp only [Category.assoc, select_coord, Equiv.symm_apply_apply, concatIndexed_coord]

end CategoryTheory.higherInfinitesimalsTuple
