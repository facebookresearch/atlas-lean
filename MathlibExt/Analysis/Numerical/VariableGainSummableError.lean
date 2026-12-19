/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variable gains and summable errors

Consider `a (n + 1) ≤ q n * a n + e n`, with gains in `[0, 1]` and
nonnegative errors. Restarting the estimate at any index bounds the state
by the restarted gain product times the starting state, plus the sum of
errors since that start. If the restarted products tend to zero and the
errors are summable, a nonnegative state tends to zero. Restarting matters
when a single early zero gain makes the product from the origin vanish.
-/

public section

open Filter Topology BigOperators

/-- A restarted product and error partial-sum difference bound the state along a finite tail. -/
theorem recurrence_le_restart_product_add_error (a q e : ℕ → ℝ)
    (gainNonneg : ∀ n, 0 ≤ q n) (gainLeOne : ∀ n, q n ≤ 1) (errNonneg : ∀ n, 0 ≤ e n)
    (step : ∀ n, a (n + 1) ≤ q n * a n + e n) (N n : ℕ) :
    a (N + n) ≤ (∏ k ∈ Finset.range n, q (N + k)) * a N +
      ((∑ k ∈ Finset.range (N + n), e k) - (∑ k ∈ Finset.range N, e k)) := by
  let P (j : ℕ) := ∏ k ∈ Finset.range j, q (N + k)
  let S (j : ℕ) := ∑ k ∈ Finset.range j, e k
  change a (N + n) ≤ P n * a N + (S (N + n) - S N)
  have grow (j : ℕ) : S N ≤ S (N + j) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr
        ((Finset.mem_range.mp hk).trans_le (Nat.le_add_right N j)))
      (fun k _ _ ↦ errNonneg k)
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have nextProduct : P (n + 1) = P n * q (N + n) := Finset.prod_range_succ _ _
    have nextError : S (N + n + 1) = S (N + n) + e (N + n) := Finset.sum_range_succ _ _
    change a (N + n + 1) ≤ P (n + 1) * a N + (S (N + n + 1) - S N)
    rw [nextProduct, nextError]
    have scaled := mul_le_mul_of_nonneg_left ih (gainNonneg (N + n))
    have errorScaled : q (N + n) * (S (N + n) - S N) ≤ S (N + n) - S N := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (gainLeOne (N + n)) (sub_nonneg.mpr (grow n))
    calc
      a (N + n + 1) ≤ q (N + n) * a (N + n) + e (N + n) := step _
      _ ≤ q (N + n) * (P n * a N + (S (N + n) - S N)) + e (N + n) :=
        add_le_add scaled (le_refl _)
      _ = (P n * q (N + n)) * a N + (q (N + n) * (S (N + n) - S N) + e (N + n)) :=
        by ring
      _ ≤ (P n * q (N + n)) * a N + (S (N + n) + e (N + n) - S N) := by
        linarith [errorScaled]

/-- Vanishing gain products from every restart and summable nonnegative errors imply
convergence to zero. No uniform gain strictly below one is required. -/
theorem tendsto_zero_of_restarted_gain_products (a q e : ℕ → ℝ)
    (state : ∀ n, 0 ≤ a n) (gainNonneg : ∀ n, 0 ≤ q n) (gainLeOne : ∀ n, q n ≤ 1)
    (errNonneg : ∀ n, 0 ≤ e n) (errors : Summable e)
    (step : ∀ n, a (n + 1) ≤ q n * a n + e n)
    (decay : ∀ N, Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (N + k)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp errors.hasSum.tendsto_sum_nat (ε / 3) hthird
  have decayScaled : Tendsto (fun n ↦ (∏ k ∈ Finset.range n, q (N + k)) * a N) atTop
      (𝓝 0) := by
    simpa only [zero_mul] using (decay N).mul_const (a N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp decayScaled (ε / 3) hthird
  refine ⟨N + M, ?_⟩
  intro n hn
  have hnN : N ≤ n := (Nat.le_add_right N M).trans hn
  have hm : M ≤ n - N := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hn)
  have bound := recurrence_le_restart_product_add_error a q e gainNonneg gainLeOne
    errNonneg step N (n - N)
  rw [Nat.add_sub_of_le hnN] at bound
  have partialN := hN N le_rfl
  have partialNow := hN n hnN
  rw [Real.dist_eq, abs_lt] at partialN partialNow
  have small := hM (n - N) hm
  rw [Real.dist_eq, sub_zero] at small
  have productSmall := (le_abs_self _).trans_lt small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (state n)]
  linarith [partialN.1, partialNow.2, productSmall, bound]
