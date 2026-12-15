/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Pointwise decay through fixed finite dependencies

Suppose the next value at each coordinate satisfies a contractive bound in
terms of a fixed finite set of neighboring coordinates and the local error.
For a bounded trajectory, a finite window makes the contribution of its
starting state small. Only finitely many coordinates supply errors to that
window, so pointwise vanishing of the errors suffices for pointwise decay.
The whole index type need not be finite, and the decay need not be uniform.
-/

public section

open Filter Topology

variable {ι : Type*}

private def dependencyCone [DecidableEq ι] (s : ι → Finset ι) : ℕ → ι → Finset ι
  | 0, _ => ∅
  | d + 1, i => insert i ((s i).biUnion (dependencyCone s d))

private theorem abs_le_dependency_window [DecidableEq ι] (s : ι → Finset ι) (x e : ℕ → ι → ℝ)
    {ρ B b : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (step : ∀ (k : ℕ) (i : ι) (u : ℝ), 0 ≤ u →
      (∀ j ∈ s i, |x k j| ≤ u) → |x (k + 1) i| ≤ ρ * u + |e k i|)
    (N : ℕ) (start : ∀ i, |x N i| ≤ B) (d : ℕ) (i : ι)
    (errors : ∀ k ≥ N, ∀ j ∈ dependencyCone s d i, |e k j| ≤ b) :
    |x (N + d) i| ≤ ρ ^ d * B + (d : ℝ) * b := by
  induction d generalizing i with
  | zero => simpa using start i
  | succ d ih =>
    have neighbors (j : ι) (hj : j ∈ s i) : |x (N + d) j| ≤ ρ ^ d * B + (d : ℝ) * b :=
      ih j (fun k hk l hl ↦ errors k hk l (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨j, hj, hl⟩)))
    have budget : 0 ≤ ρ ^ d * B + (d : ℝ) * b :=
      add_nonneg (mul_nonneg (pow_nonneg hρ0 d) hB) (mul_nonneg (Nat.cast_nonneg d) hb)
    have root := errors (N + d) (Nat.le_add_right _ _)
      i (Finset.mem_insert_self i ((s i).biUnion (dependencyCone s d)))
    have h := step (N + d) i _ budget neighbors
    have cost := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg (Nat.cast_nonneg d) hb)
    rw [Nat.add_succ, Nat.cast_succ, pow_succ]
    linarith only [h, root, cost]

private theorem finite_errors_small (e : ℕ → ι → ℝ)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (b : ℝ) (hb : 0 < b)
    (s : Finset ι) : ∃ N, ∀ k ≥ N, ∀ i ∈ s, |e k i| ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | insert i s _ ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (vanish i) b hb
    refine ⟨max N M, fun k hk j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have small := hM k ((le_max_right N M).trans hk)
      rw [Real.dist_eq, sub_zero] at small
      exact small.le
    · exact hN k ((le_max_left N M).trans hk) j hj

/-- For a uniformly bounded trajectory with a fixed finite dependency set at each
coordinate and a common local contraction factor, pointwise vanishing errors imply
pointwise convergence to zero. No uniform error bound tending to zero is required. -/
theorem tendsto_zero_of_finite_dependency (s : ι → Finset ι) (x e : ℕ → ι → ℝ)
    {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (bounded : ∀ k i, |x k i| ≤ B)
    (step : ∀ (k : ℕ) (i : ι) (u : ℝ), 0 ≤ u →
      (∀ j ∈ s i, |x k j| ≤ u) → |x (k + 1) i| ≤ ρ * u + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have decays : Tendsto (fun d ↦ ρ ^ d * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const B
  obtain ⟨d, small⟩ := Metric.tendsto_atTop.mp decays (ε / 2) (half_pos hε)
  have first := small d le_rfl
  rw [Real.dist_eq, sub_zero] at first
  have transient : ρ ^ d * B < ε / 2 := (le_abs_self _).trans_lt first
  have d0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have denominator : 0 < (d : ℝ) + 1 := by linarith
  let b := ε / 2 / ((d : ℝ) + 1)
  have hb : 0 < b := div_pos (half_pos hε) denominator
  have forcing : (d : ℝ) * b ≤ ε / 2 := calc
    (d : ℝ) * b ≤ ((d : ℝ) + 1) * b :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ denominator.ne'
  obtain ⟨N, hN⟩ := finite_errors_small e vanish b hb (dependencyCone s d i)
  refine ⟨N + d, fun k hk ↦ ?_⟩
  have dk : d ≤ k := (Nat.le_add_left d N).trans hk
  have Nk : N ≤ k - d := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hk)
  have win := abs_le_dependency_window s x e hρ0 hρ1.le hB hb.le (N := k - d)
    step (bounded (k - d)) d i (fun j hj ↦ hN j (Nk.trans hj))
  rw [Nat.sub_add_cancel dk] at win
  rw [Real.dist_eq, sub_zero]
  linarith only [win, transient, forcing]
