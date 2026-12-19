/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-gain recurrences with bounded unit response

For nonnegative gains, the recurrence with zero initial state and unit
input bounds the effect of every uniformly bounded tail of errors. If
that response stays bounded and homogeneous products tend to zero from
each restart, vanishing errors yield convergence to zero. The errors may
be signed and need not be summable.
-/

public section

open Filter Topology BigOperators

/-- Response of a scalar recurrence to unit input and zero initial state. -/
@[expose] noncomputable def recurrenceUnitResponse (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q n * recurrenceUnitResponse q n + 1

/-- The unit response is nonnegative if every gain is nonnegative. -/
theorem recurrenceUnitResponse_nonneg (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (n : ℕ) :
    0 ≤ recurrenceUnitResponse q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (mul_nonneg (hq n) ih) zero_le_one

/-- From a restart index, a nonnegative tail error ceiling contributes at most that
ceiling times the full unit response. No upper bound on the individual gains is needed. -/
theorem recurrence_le_restart_product_add_unitResponse (a q e : ℕ → ℝ)
    (hq : ∀ k, 0 ≤ q k) (step : ∀ k, a (k + 1) ≤ q k * a k + e k) (N : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (tail : ∀ k ≥ N, e k ≤ b) (n : ℕ) :
    a (N + n) ≤ (∏ k ∈ Finset.range n, q (N + k)) * a N +
      b * recurrenceUnitResponse q (N + n) := by
  let P (j : ℕ) := ∏ k ∈ Finset.range j, q (N + k)
  change a (N + n) ≤ P n * a N + b * recurrenceUnitResponse q (N + n)
  induction n with
  | zero =>
    simpa [P] using le_add_of_nonneg_right (a := a N)
      (mul_nonneg hb (recurrenceUnitResponse_nonneg q hq N))
  | succ n ih =>
    have next : P (n + 1) = P n * q (N + n) := Finset.prod_range_succ _ _
    rw [Nat.add_succ, next]
    calc
      a (N + n + 1) ≤ q (N + n) * a (N + n) + e (N + n) := step _
      _ ≤ q (N + n) * (P n * a N + b * recurrenceUnitResponse q (N + n)) + b :=
        add_le_add (mul_le_mul_of_nonneg_left ih (hq _)) (tail _ (Nat.le_add_right _ _))
      _ = (P n * q (N + n)) * a N + b * recurrenceUnitResponse q (N + n + 1) := by
        rw [recurrenceUnitResponse]
        ring

/-- Decay after every restart and a bounded unit response suffice for a nonnegative
state to tend to zero under vanishing additive errors. -/
theorem tendsto_zero_of_boundedUnitResponse (a q e : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k) (hq : ∀ k, 0 ≤ q k)
    (step : ∀ k, a (k + 1) ≤ q k * a k + e k)
    (decay : ∀ N, Tendsto (fun n ↦ ∏ k ∈ Finset.range n, q (N + k)) atTop (𝓝 0))
    {C : ℝ} (bounded : ∀ n, recurrenceUnitResponse q n ≤ C)
    (errors : Tendsto e atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hC : 0 ≤ C := (recurrenceUnitResponse_nonneg q hq 0).trans (bounded 0)
  have hCpos : 0 < C + 1 := by linarith
  let b := ε / 2 / (C + 1)
  have hb : 0 < b := div_pos (half_pos hε) hCpos
  have spend : b * C ≤ ε / 2 := calc
    b * C ≤ b * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hb.le
    _ = ε / 2 := div_mul_cancel₀ _ hCpos.ne'
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp errors b hb
  have tail (k : ℕ) (hk : N ≤ k) : e k ≤ b := by
    have h := hN k hk
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have homogeneous : Tendsto (fun n ↦ (∏ k ∈ Finset.range n, q (N + k)) * a N)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (decay N).mul_const (a N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp homogeneous (ε / 2) (half_pos hε)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  have nN : N ≤ n := (Nat.le_add_right N M).trans hn
  have nM : M ≤ n - N := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hn)
  have bound := recurrence_le_restart_product_add_unitResponse a q e hq step N hb.le tail (n - N)
  rw [Nat.add_sub_of_le nN] at bound
  have small := hM (n - N) nM
  rw [Real.dist_eq, sub_zero] at small
  have first := (le_abs_self _).trans_lt small
  have second := (mul_le_mul_of_nonneg_left (bounded n) hb.le).trans spend
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)]
  linarith [first, second]
