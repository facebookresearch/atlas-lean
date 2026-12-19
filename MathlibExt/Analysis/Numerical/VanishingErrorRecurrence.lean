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
# Geometric recurrences with vanishing errors

Center a recurrence of the form `a (n + 1) ≤ q * a n + e n` at a tail
error budget `b`. When the errors are at most `(1 - q) * b`, the centered
upper bound decays geometrically. If `0 ≤ q < 1` and the errors tend to
zero, a nonnegative `a` tends to zero without requiring summable errors.
Applying this to distance from a fixed point gives convergence of inexact
contraction iterates.
-/

public section

open Filter Topology

/-- An upper bound on tail errors yields a centered geometric bound from any start index. -/
theorem geometric_recurrence_le_of_tail_bound (a e : ℕ → ℝ) {q b : ℝ} (hq : 0 ≤ q)
    (step : ∀ n, a (n + 1) ≤ q * a n + e n) (N : ℕ)
    (tailBound : ∀ n ≥ N, e n ≤ (1 - q) * b) (n : ℕ) :
    a (N + n) ≤ q ^ n * (a N - b) + b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ]
    calc
      a (N + n + 1) ≤ q * a (N + n) + e (N + n) := step _
      _ ≤ q * (q ^ n * (a N - b) + b) + (1 - q) * b :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq) (tailBound _ (Nat.le_add_right _ _))
      _ = q ^ (n + 1) * (a N - b) + b := by rw [pow_succ]; ring

/-- A nonnegative sequence with strict geometric decay up to vanishing errors tends to zero. -/
theorem tendsto_zero_of_geometric_recurrence (a e : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (nonneg : ∀ n, 0 ≤ a n) (err : Tendsto e atTop (𝓝 0))
    (step : ∀ n, a (n + 1) ≤ q * a n + e n) : Tendsto a atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hδ : 0 < (1 - q) * (ε / 2) := mul_pos (sub_pos.mpr hq') (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp err _ hδ
  have tailBound (n : ℕ) (hn : N ≤ n) : e n ≤ (1 - q) * (ε / 2) := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans (le_of_lt h)
  have geometric : Tendsto (fun n : ℕ ↦ q ^ n * (a N - ε / 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (a N - ε / 2)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp geometric (ε / 2) (half_pos hε)
  refine ⟨N + M, ?_⟩
  intro n hn
  have starts : N ≤ n := (Nat.le_add_right N M).trans hn
  have inTail : M ≤ n - N := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hn)
  have bound := geometric_recurrence_le_of_tail_bound a e hq step N tailBound (n - N)
  rw [Nat.add_sub_of_le starts] at bound
  have small := hM (n - N) inTail
  rw [Real.dist_eq, sub_zero] at small
  have upper := (le_abs_self (q ^ (n - N) * (a N - ε / 2))).trans_lt small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg n)]
  linarith

/-- An inexact orbit of a contraction converges to a supplied fixed point when its one-step
errors tend to zero. No completeness or error summability is required. -/
theorem tendsto_fixedPoint_of_vanishing_contraction_error {X : Type*} [PseudoMetricSpace X]
    (f : X → X) (u : ℕ → X) (p : X) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (lip : ∀ x y, dist (f x) (f y) ≤ q * dist x y) (fixed : f p = p)
    (err : Tendsto (fun n ↦ dist (u (n + 1)) (f (u n))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 p) := by
  have step (n : ℕ) : dist (u (n + 1)) p ≤
      q * dist (u n) p + dist (u (n + 1)) (f (u n)) := by
    have h : dist (f (u n)) p ≤ q * dist (u n) p := by
      simpa only [fixed] using lip (u n) p
    exact (dist_triangle (u (n + 1)) (f (u n)) p).trans (by
      rw [add_comm]
      exact add_le_add_left h _)
  have small := tendsto_zero_of_geometric_recurrence (fun n ↦ dist (u n) p)
    (fun n ↦ dist (u (n + 1)) (f (u n))) hq hq' (fun _ ↦ dist_nonneg) err step
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp small ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hN n hn
