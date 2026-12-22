/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Oettli–Prager feasibility of a componentwise interval system

For a fixed candidate vector, each row has its own residual and error budget. In a feasible
row the residual divided by the budget selects an admissible perturbation of every entry and
of the right-hand side simultaneously. An inactive row needs no division by a positive number.
-/

public section

open Finset

namespace Matrix

/-- **Oettli–Prager criterion for a solution of an interval linear system.**
Let $A_0,\Delta$ be real $m\times n$ matrices, $b_0,\delta$ be real $m$-vectors, and suppose
$\Delta,\delta$ are entrywise nonnegative. A fixed real $n$-vector $x$ solves $Ax=b$ for some
$A,b$ with $|A-A_0|\le\Delta$ and $|b-b_0|\le\delta$ if and only if
$|A_0x-b_0|\le\Delta|x|+\delta$. All inequalities and absolute values are entrywise.
Zero radii are allowed, so specified entries can be held fixed.

Source: J. Horáček and M. Hladík, *Computing enclosures of overdetermined interval linear
systems*, Reliable Computing 19(2) (2013), 142–155; read in arXiv:1304.4738v1, §2, pp. 2–3,
and §7, p. 9, the unnumbered Oettli–Prager theorem (https://arxiv.org/pdf/1304.4738v1).
They state the criterion, attributing it to Oettli and Prager, in their study of overdetermined
systems. The proof here does not require $m>n$ and includes empty dimensions. -/
theorem exists_mulVec_eq_of_interval_iff {m n : ℕ} (A₀ Δ : Matrix (Fin m) (Fin n) ℝ)
    (b₀ δ : Fin m → ℝ) (x : Fin n → ℝ) (hΔ : ∀ i j, 0 ≤ Δ i j) (hδ : ∀ i, 0 ≤ δ i) :
    (∃ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), (∀ i j, |A i j - A₀ i j| ≤ Δ i j) ∧
      (∀ i, |b i - b₀ i| ≤ δ i) ∧ A *ᵥ x = b) ↔
      ∀ i, |(A₀ *ᵥ x) i - b₀ i| ≤ (Δ *ᵥ fun j ↦ |x j|) i + δ i := by
  classical
  constructor
  · rintro ⟨A, b, hA, hb, heq⟩ i
    have row : (A₀ *ᵥ x) i - b₀ i = (∑ j, (A₀ i j - A i j) * x j) + (b i - b₀ i) := by
      rw [← heq]; simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib]; ring
    rw [row]; refine (abs_add_le _ _).trans (add_le_add ?_ (hb i))
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
  · intro h
    let r := fun i ↦ (A₀ *ᵥ x) i - b₀ i
    let t := fun i ↦ (Δ *ᵥ fun j ↦ |x j|) i + δ i
    let θ := fun i ↦ r i / t i
    have budget (i) : 0 ≤ t i := (abs_nonneg _).trans (h i)
    have frac (i) : |θ i| ≤ 1 ∧ θ i * t i = r i := by
      by_cases hz : t i = 0
      · have hr : r i = 0 := abs_nonpos_iff.mp (hz ▸ (show |r i| ≤ t i from h i))
        simp [θ, hz, hr]
      · have hp := lt_of_le_of_ne (budget i) (Ne.symm hz)
        exact ⟨by simpa [θ, abs_div, abs_of_pos hp, div_le_iff₀ hp] using h i,
          div_mul_cancel₀ _ hz⟩
    let s (j : Fin n) : ℝ := if 0 ≤ x j then 1 else -1
    have sign_abs (j) : |s j| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have sign_mul (j) : s j * x j = |x j| := by
      dsimp [s]; split_ifs with pos
      · simp [abs_of_nonneg pos]
      · simp [abs_of_neg (lt_of_not_ge pos)]
    let A : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ A₀ i j - θ i * Δ i j * s j
    let b := fun i ↦ b₀ i + θ i * δ i
    refine ⟨A, b, ?_, ?_, ?_⟩
    · intro i j; change |A₀ i j - θ i * Δ i j * s j - A₀ i j| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_mul, sign_abs, mul_one, abs_mul, abs_of_nonneg (hΔ i j)]
      simpa using mul_le_mul_of_nonneg_right (frac i).1 (hΔ i j)
    · intro i; change |b₀ i + θ i * δ i - b₀ i| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (hδ i)]
      simpa using mul_le_mul_of_nonneg_right (frac i).1 (hδ i)
    · funext i
      change (∑ j, (A₀ i j - θ i * Δ i j * s j) * x j) = b₀ i + θ i * δ i
      simp_rw [sub_mul, mul_assoc _ (s _) _, sign_mul, mul_assoc (θ i)]
      rw [sum_sub_distrib, ← mul_sum]
      have balance := (frac i).2
      change θ i * ((∑ j, Δ i j * |x j|) + δ i) = (∑ j, A₀ i j * x j) - b₀ i at balance
      linarith only [balance]

end Matrix
