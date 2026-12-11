/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped Classical in
/-- **Block-selection discrepancy.** Let the universe consist of disjoint finite nonempty
blocks. Alice chooses a uniform subset of the universe and Bob independently chooses a uniform
point in each block. On every rectangle the absolute expected signed parity of the blockwise
disjointness bits, with zero contribution outside the rectangle, is at most the reciprocal of
the square root of the product of the block sizes. Bits marked true denote membership in
Alice's set, so the disjointness sign is negative precisely at unmarked selected positions.

Source: A. Rao and A. Yehudayoff, [*Communication
Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf), 2016-02-22 author
draft, Lemma 5.9, pp. 68–69, bounds the signed rectangle expectation by the reciprocal square
root of the product of block sizes. The absolute-value formulation for the stated sign
convention is proved here. -/
theorem block_selection_discrepancy {m n : ℕ} (I : Fin m → Type*) [∀ j, Fintype (I j)]
    [∀ j, Nonempty (I j)] (e : (Σ j, I j) ≃ Fin n) (A : Finset (BoolCube n))
    (B : Finset ((j : Fin m) → I j)) :
    let coords := fun (y : (j : Fin m) → I j) => univ.image (fun j => e ⟨j, y j⟩)
    |𝔼 y, if y ∈ B then 𝔼 x, if x ∈ A then cubeChi n (coords y) x else 0 else 0| ≤
      Real.sqrt (1 / ∏ j, (Fintype.card (I j) : ℝ)) := by
  classical
  intro coords
  let a (x : BoolCube n) : ℝ := if x ∈ A then 1 else 0
  let coef (y) := boolFourierCoeff n a (coords y)
  have row (y) : (𝔼 x, if x ∈ A then cubeChi n (coords y) x else 0) = coef y := by
    rw [show coef y = _ from boolFourierCoeff_eq_expect a (coords y)]
    exact expect_congr rfl fun x _ => by by_cases h : x ∈ A <;> simp [a,h]
  have inj : Function.Injective coords := by
    intro u v h; funext j
    have mem : e ⟨j,u j⟩ ∈ coords v := h ▸ mem_image_of_mem _ (mem_univ j)
    obtain ⟨l,_,eq⟩ := mem_image.mp mem
    have eq' := e.injective eq
    obtain rfl : l = j := congrArg Sigma.fst eq'
    exact (sigma_mk_injective eq').symm
  have energy : (∑ y, coef y ^ 2) ≤ 1 := by
    calc _ = ∑ S ∈ univ.image coords, boolFourierCoeff n a S ^ 2 :=
          (sum_image (fun _ _ _ _ h => inj h)).symm
      _ ≤ ∑ S, boolFourierCoeff n a S ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sq_nonneg _)
      _ = 𝔼 x, a x ^ 2 := (expect_sq_eq_sum_boolFourierCoeff_sq a).symm
      _ ≤ 𝔼 _x : BoolCube n, (1:ℝ) := expect_le_expect fun x _ => by dsimp [a]; split <;> norm_num
      _ = _ := Fintype.expect_const _
  simp_rw [row]
  let b (y : (j : Fin m) → I j) : ℝ := if y ∈ B then 1 else 0
  have mask (y) : (if y ∈ B then coef y else 0) = b y * coef y := by
    by_cases h : y ∈ B <;> simp [b,h]
  simp_rw [mask]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have bound : (𝔼 y, b y ^ 2) ≤ 1 := by
    refine (expect_le_expect (g := fun _ => (1 : ℝ)) (fun y _ => ?_)).trans_eq
      (Fintype.expect_const _)
    dsimp [b]; split <;> norm_num
  refine (expect_mul_sq_le_sq_mul_sq univ b coef).trans ?_
  have t := mul_le_mul_of_nonneg_right bound
    (expect_nonneg (s := univ) (fun y _ => sq_nonneg (coef y)))
  rw [one_mul] at t
  refine t.trans ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod]
  exact div_le_div_of_nonneg_right energy (by positivity)

end BooleanCube
