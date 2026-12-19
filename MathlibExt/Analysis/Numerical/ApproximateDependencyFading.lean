/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Pointwise fading with approximately finite dependencies

A local contraction may depend on infinitely many coordinates, provided for
each tolerance and output coordinate one finite set suffices to control a
step up to that tolerance, uniformly in time. Pointwise vanishing errors
then suffice for pointwise decay of a uniformly bounded trajectory. A
nonnegative summable kernel with row sums bounded strictly below one
satisfies the finite approximation condition.
-/

public section

open Filter Topology BigOperators

variable {ι : Type*}

private theorem eventually_abs_le_depth (x e : ℕ → ι → ℝ) {ρ B b : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B) (hb : 0 < b)
    (bounded : ∀ k i, |x k i| ≤ B)
    (approx : ∀ (i : ι) (δ : ℝ), 0 < δ → ∃ s : Finset ι,
      ∀ (k : ℕ) (u : ℝ), 0 ≤ u → (∀ j ∈ s, |x k j| ≤ u) →
        |x (k + 1) i| ≤ ρ * u + |e k i| + δ)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (d : ℕ) (i : ι) :
    ∀ᶠ k in atTop, |x k i| ≤ ρ ^ d * B + (d : ℝ) * b := by
  induction d generalizing i with
  | zero =>
    apply eventually_atTop.mpr
    refine ⟨0, fun k _ ↦ ?_⟩
    simpa using bounded k i
  | succ d ih =>
    obtain ⟨s, step⟩ := approx i (b / 2) (half_pos hb)
    have all : ∀ᶠ k in atTop, ∀ j ∈ s, |x k j| ≤ ρ ^ d * B + (d : ℝ) * b :=
      (eventually_all_finset s).mpr (fun j _ ↦ ih j)
    obtain ⟨N, hN⟩ := eventually_atTop.mp all
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp (vanish i) (b / 2) (half_pos hb)
    have u0 : 0 ≤ ρ ^ d * B + (d : ℝ) * b :=
      add_nonneg (mul_nonneg (pow_nonneg hρ0 d) hB) (mul_nonneg (Nat.cast_nonneg d) hb.le)
    apply eventually_atTop.mpr
    refine ⟨max N L + 1, ?_⟩
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : max N L ≤ j := by omega
    have small := hL j ((le_max_right N L).trans hj)
    rw [Real.dist_eq, sub_zero] at small
    have h := step j _ u0 (hN j ((le_max_left N L).trans hj))
    have cost := mul_le_mul_of_nonneg_right hρ1 (mul_nonneg (Nat.cast_nonneg d) hb.le)
    rw [Nat.cast_succ, pow_succ]
    linarith only [h, small, cost]

/-- Pointwise vanishing errors give pointwise decay when the local step has a common
contraction factor and can be approximated by a fixed finite set at each precision. -/
theorem tendsto_zero_of_approximate_finite_dependency (x e : ℕ → ι → ℝ) {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (bounded : ∀ k i, |x k i| ≤ B)
    (approx : ∀ (i : ι) (δ : ℝ), 0 < δ → ∃ s : Finset ι,
      ∀ (k : ℕ) (u : ℝ), 0 ≤ u → (∀ j ∈ s, |x k j| ≤ u) →
        |x (k + 1) i| ≤ ρ * u + |e k i| + δ)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have decay : Tendsto (fun d ↦ ρ ^ d * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const B
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp decay (ε / 2) (half_pos hε)
  have near := hd d le_rfl
  rw [Real.dist_eq, sub_zero] at near
  have first : ρ ^ d * B < ε / 2 := (le_abs_self _).trans_lt near
  have denominator : 0 < (d : ℝ) + 1 := by positivity
  let b := ε / 2 / ((d : ℝ) + 1)
  have hb : 0 < b := div_pos (half_pos hε) denominator
  have cost : (d : ℝ) * b ≤ ε / 2 := calc
    (d : ℝ) * b ≤ ((d : ℝ) + 1) * b :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε / 2 := by rw [mul_comm]; exact div_mul_cancel₀ _ denominator.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_abs_le_depth x e hρ0 hρ1.le hB hb bounded approx vanish d i)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h := hN k hk
  rw [Real.dist_eq, sub_zero]
  linarith only [h, first, cost]

/-- A nonnegative summable kernel with row sums at most `ρ < 1` gives pointwise
fading under pointwise vanishing errors, even when each row has infinite support. -/
theorem tendsto_zero_of_summable_dependency_kernel (read : ι → ℕ → ι)
    (w : ι → ℕ → ℝ) (x e : ℕ → ι → ℝ) {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (bounded : ∀ k i, |x k i| ≤ B)
    (nonnegative : ∀ i j, 0 ≤ w i j) (summable : ∀ i, Summable (w i))
    (mass : ∀ i, (∑' j, w i j) ≤ ρ)
    (step : ∀ k i, |x (k + 1) i| ≤ (∑' j, w i j * |x k (read i j)|) + |e k i|)
    (vanish : ∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun k ↦ x k i) atTop (𝓝 0) := by
  classical
  apply tendsto_zero_of_approximate_finite_dependency x e hρ0 hρ1 hB bounded ?_ vanish i
  intro a δ hδ
  have den : 0 < B + 1 := by linarith
  have hs := (summable a).hasSum.tendsto_sum_nat
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hs (δ / (B + 1)) (div_pos hδ den)
  have near := hm m le_rfl
  rw [Real.dist_eq] at near
  have split := (summable a).sum_add_tsum_nat_add m
  have tail : (∑' j, w a (j + m)) ≤ δ / (B + 1) := by
    have h := (neg_le_abs (∑ j ∈ Finset.range m, w a j - ∑' j, w a j)).trans near.le
    linarith only [split, h]
  have prefixMass : (∑ j ∈ Finset.range m, w a j) ≤ ρ := by
    have tail0 : 0 ≤ ∑' j, w a (j + m) := tsum_nonneg (fun j ↦ nonnegative a (j + m))
    have hm := mass a
    linarith only [split, tail0, hm]
  refine ⟨(Finset.range m).image (read a), fun k u hu localBound ↦ ?_⟩
  let f (j : ℕ) := w a j * |x k (read a j)|
  have fsum : Summable f := ((summable a).mul_right B).of_nonneg_of_le
    (fun j ↦ mul_nonneg (nonnegative a j) (abs_nonneg _))
    (fun j ↦ mul_le_mul_of_nonneg_left (bounded k (read a j)) (nonnegative a j))
  have prefixBound : (∑ j ∈ Finset.range m, f j) ≤ ρ * u := calc
    _ ≤ ∑ j ∈ Finset.range m, w a j * u := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (localBound _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
        (nonnegative a j)
    _ = (∑ j ∈ Finset.range m, w a j) * u := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right prefixMass hu
  have wtail := (summable_nat_add_iff m).mpr (summable a)
  have ftail := (summable_nat_add_iff m).mpr fsum
  have tailBound : (∑' j, f (j + m)) ≤ δ := calc
    _ ≤ ∑' j, w a (j + m) * B := ftail.tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (bounded k (read a (j + m))) (nonnegative a _))
      (wtail.mul_right B)
    _ = (∑' j, w a (j + m)) * B := wtail.tsum_mul_right B
    _ ≤ (δ / (B + 1)) * B := mul_le_mul_of_nonneg_right tail hB
    _ ≤ (δ / (B + 1)) * (B + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_nonneg hδ.le den.le)
    _ = δ := div_mul_cancel₀ _ den.ne'
  have fsplit := fsum.sum_add_tsum_nat_add m
  have h := step k a
  change |x (k + 1) a| ≤ (∑' j, f j) + |e k a| at h
  linarith only [h, fsplit, prefixBound, tailBound]
