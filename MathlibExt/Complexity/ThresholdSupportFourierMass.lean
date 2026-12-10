/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Fourier mass on a threshold support.** Suppose a Boolean function $f$ is represented
by a nonzero threshold polynomial whose monomials belong to a family $F$. Then the sum of
$|\widehat f(S)|$ over $S\in F$ is at least one. The sign at a tie is taken to be positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §5.1, Theorem 5.10, p. 116.
The source uses a nonvanishing separator. Here it suffices that the separator is not
identically zero. -/
theorem threshold_support_mass {n : ℕ} (p : BoolCube n → ℝ) (F : Finset (Finset (Fin n)))
    (nz : ∃ x, p x ≠ 0) (supp : ∀ S ∉ F, boolFourierCoeff n p S = 0) :
    let f := fun x => if 0 ≤ p x then (1 : ℝ) else -1
    1 ≤ ∑ S ∈ F, |boolFourierCoeff n f S| := by
  intro f
  let m := 𝔼 x, |p x|
  have pos : 0 < m := by
    obtain ⟨x,hx⟩ := nz
    rw [show m = _ from Fintype.expect_eq_sum_div_card _]
    exact div_pos (sum_pos' (fun _ _ => abs_nonneg _) ⟨x,mem_univ _,abs_pos.mpr hx⟩)
      (show (0 : ℝ) < Fintype.card (BoolCube n) by exact_mod_cast Fintype.card_pos)
  have point x : f x * p x = |p x| := by
    by_cases h : 0 ≤ p x
    · simp [f,h,abs_of_nonneg]
    · simp [f,h,abs_of_neg (lt_of_not_ge h)]
  have bound S : |boolFourierCoeff n p S| ≤ m := by
    rw [boolFourierCoeff_eq_expect]
    apply (abs_expect_le ..).trans
    apply expect_le_expect; intro x _
    rcases cubeChi_eq_one_or_neg_one S x with h|h <;> simp [h]
  have corr : (∑ S ∈ F, boolFourierCoeff n f S * boolFourierCoeff n p S) = m := by
    calc _ = ∑ S, boolFourierCoeff n f S * boolFourierCoeff n p S :=
           sum_subset (subset_univ _) fun S _ notin => by simp [supp S notin]
         _ = 𝔼 x, f x * p x := (expect_mul_eq_sum_boolFourierCoeff_mul ..).symm
         _ = m := expect_congr rfl fun x _ => point x
  have le : m ≤ (∑ S ∈ F, |boolFourierCoeff n f S|) * m := by
    conv_lhs => rw [← corr]
    rw [sum_mul]; apply sum_le_sum; intro S _
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact bound S)
  exact le_of_not_gt (fun bad => by nlinarith only [mul_lt_mul_of_pos_right bad pos,le])

end BooleanCube
