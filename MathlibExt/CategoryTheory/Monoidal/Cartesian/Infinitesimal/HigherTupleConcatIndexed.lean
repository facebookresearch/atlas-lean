/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcat

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Finite indexed concatenations of higher tuples

Higher tuples of different orders over one ring can be assembled from a finite family of
blocks. The target order is the sum of the input orders, and the target labels enumerate the
dependent sum of block labels. A word of length one more than the total order has too many
positions in some block. Its subword at those positions vanishes in that block, even if
some positions select the same label.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w

private theorem coordinate_cast {B M : Type*} {n : B → ℕ}
    (x : ∀ b, Fin (n b) → M) (label : Σ b, Fin (n b)) {b : B} (h : label.1 = b) :
    x label.1 label.2 = x b (h ▸ label.2) := by
  cases h
  rfl

private theorem indexedWord_eq_zero {B M : Type*} [Fintype B] [CommMonoidWithZero M]
    (k n : B → ℕ) (x : ∀ b, Fin (n b) → M)
    (hx : ∀ b (word : Fin (k b + 1) → Fin (n b)), ∏ j, x b (word j) = 0)
    (word : Fin ((∑ b, k b) + 1) → Σ b, Fin (n b)) :
    (∏ j, x (word j).1 (word j).2) = 0 := by
  classical
  let tag := fun j ↦ (word j).1
  let fiber := fun b ↦ {j // tag j = b}
  have htotal : ∑ b, Fintype.card (fiber b) = (∑ b, k b) + 1 :=
    Fintype.card_sigma.symm.trans
      ((Fintype.card_congr (Equiv.sigmaFiberEquiv tag)).trans (Fintype.card_fin _))
  obtain ⟨b, hb⟩ : ∃ b, k b + 1 ≤ Fintype.card (fiber b) := by
    by_contra! h
    have hle : (∑ b, Fintype.card (fiber b)) ≤ ∑ b, k b :=
      Finset.sum_le_sum fun b _ ↦ Nat.le_of_lt_succ (h b)
    omega
  rw [← Fintype.prod_fiberwise tag (fun j ↦ x (word j).1 (word j).2)]
  apply Finset.prod_eq_zero (Finset.mem_univ b)
  obtain ⟨embed⟩ : Nonempty (Fin (k b + 1) ↪ fiber b) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hb)
  let chosen := Finset.univ.map embed
  have hz : ∏ j ∈ chosen, x (word j.val).1 (word j.val).2 = 0 := by
    rw [Finset.prod_map]
    let labels : Fin (k b + 1) → Fin (n b) := fun j ↦ (embed j).property ▸ (word (embed j).val).2
    calc
      _ = ∏ j, x b (labels j) :=
        Finset.prod_congr rfl fun j _ ↦ coordinate_cast x (word (embed j).val) (embed j).property
      _ = 0 := hx b labels
  rw [← Finset.prod_sdiff (Finset.subset_univ chosen), hz, mul_zero]

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] {B : Type w} [Fintype B] (k n : B → ℕ)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "D[" R "," k "," n "]" => higherInfinitesimalsTuple R k n
local notation "Blocks[" R "," k "," n "]" => (fun b ↦ higherInfinitesimalsTuple R (k b) (n b))

variable [∀ b, HasProduct (fun _ : Fin (n b) ↦ R)]
  [∀ b, HasProduct (fun _ : Fin (k b + 1) → Fin (n b) ↦ R)]
  [∀ b, HasTupleEqualizer[R,k b,n b]]
  [HasProduct Blocks[R,k,n]] {N : ℕ} [HasProduct (fun _ : Fin N ↦ R)]
  [HasProduct (fun _ : Fin ((∑ b, k b) + 1) → Fin N ↦ R)]
  [HasTupleEqualizer[R,(∑ b, k b),N]]

/-- Concatenate the native higher tuples into the native tuple of the summed order.
The equivalence gives the order of the labels in the target. -/
@[no_expose]
def concatIndexed (e : (Σ b, Fin (n b)) ≃ Fin N) :
    (∏ᶜ Blocks[R,k,n]) ⟶ D[R,(∑ b, k b),N] :=
  lift R (∑ b, k b) N
    (fun i ↦ Pi.π Blocks[R,k,n] (e.symm i).1 ≫
      coord R (k (e.symm i).1) (n (e.symm i).1) (e.symm i).2)
    (fun word ↦ indexedWord_eq_zero k n
      (fun b j ↦ Pi.π Blocks[R,k,n] b ≫ coord R (k b) (n b) j)
      (fun b ↦ prod_coord R (k b) (n b) (Pi.π Blocks[R,k,n] b)) (e.symm ∘ word))

/-- Each labelled output is read by the original projection from its own block. -/
@[reassoc (attr := simp)]
theorem concatIndexed_coord (e : (Σ b, Fin (n b)) ≃ Fin N) (b : B) (j : Fin (n b)) :
    concatIndexed R k n e ≫ coord R (∑ b, k b) N (e ⟨b, j⟩) =
      Pi.π Blocks[R,k,n] b ≫ coord R (k b) (n b) j := by
  rw [concatIndexed, lift_coord]
  let f : (Σ b, Fin (n b)) → ((∏ᶜ Blocks[R,k,n]) ⟶ R) :=
    fun i ↦ Pi.π Blocks[R,k,n] i.1 ≫ coord R (k i.1) (n i.1) i.2
  exact congrArg f (e.symm_apply_apply ⟨b, j⟩)

end CategoryTheory.higherInfinitesimalsTuple
