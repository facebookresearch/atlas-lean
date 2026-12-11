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

open scoped Classical in
/-- **Total influence of a narrow DNF.** Suppose a sign-valued function on $n$ bits is true
on exactly the union of a family of terms, each prescribing the values of at most $w$
coordinates. Its total influence, the sum of its uniform coordinate-flip probabilities, is at
most $2w$. Either output sign may represent truth.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 4.7, p. 95, states the $2w$ influence bound for a width-$w$ DNF
with the book’s negative sign for truth. The formulation allowing either sign to represent
truth is proved here. -/
theorem dnf_totalInfluence_le {n w : ℕ} {ι : Type*} (J : ι → Finset (Fin n)) (b : ι → BoolCube n)
    (f : BoolCube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) (v : ℝ) (hv : v = 1 ∨ v = -1)
    (rep : ∀ x, f x = v ↔ ∃ t, ∀ i ∈ J t, x i = b t i) (width : ∀ t, (J t).card ≤ w) :
    boolTotalInfluence f ≤ 2 * w := by
  classical
  let piv (x : BoolCube n) (i : Fin n) : ℝ := if f x = v ∧ f (flipCoord x i) ≠ v then 1 else 0
  have flip (i : Fin n) : boolInfluence f i = 2 * 𝔼 x, piv x i := by
    rw [boolInfluence_eq_expect_ite_ne hf]
    have pt (x) : (if f (flipCoord x i) ≠ f x then (1 : ℝ) else 0) =
        piv x i + piv (flipCoord x i) i := by
      rcases hv with rfl | rfl <;> rcases hf x with h | h <;>
        rcases hf (flipCoord x i) with q | q <;> norm_num [piv, h, q]
    simp_rw [pt, expect_add_distrib]
    rw [expect_comp_flipCoord (fun x => piv x i) i]; ring
  have atInput (x) : ∑ i, piv x i ≤ (w : ℝ) := by
    by_cases h : f x = v
    · obtain ⟨t, ht⟩ := (rep x).mp h
      have off (i) (hi : i ∉ J t) : f (flipCoord x i) = v :=
        (rep _).mpr ⟨t, fun j hj => by
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          rw [flipCoord_apply_of_ne x ne, ht _ hj]⟩
      calc
        _ ≤ ∑ i : Fin n, if i ∈ J t then (1 : ℝ) else 0 := sum_le_sum fun i _ => by
          by_cases hi : i ∈ J t
          · unfold piv; split_ifs <;> norm_num at *
          · simp [piv, hi, off i hi]
        _ = ((J t).card : ℝ) := by simp
        _ ≤ _ := by exact_mod_cast width t
    · simp [piv, h]
  rw [boolTotalInfluence]; simp_rw [flip, ← mul_sum, ← expect_sum_comm]
  exact mul_le_mul_of_nonneg_left ((expect_le_expect (fun x _ => atInput x)).trans_eq
    (Fintype.expect_const _)) (by norm_num)

end BooleanCube
