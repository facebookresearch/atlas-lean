/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Series and limits in `ℝ≥0∞`

An extended natural number is the series of the indicators of the natural numbers below
it; shifting and cutting off series over `ℕ` in `ℝ≥0∞`; subtracting a natural number from
an extended natural number; and a bound and a limit for `ENNReal.ofReal (max 1 _)`.
-/

@[expose] public section

open Finset Filter Topology
open scoped ENNReal

namespace ENat

/-- An extended natural number `k`, as an extended nonnegative real, is the number of
natural numbers below it: `(k : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < k then 1 else 0`. -/
theorem toENNReal_eq_tsum_ite_lt (k : ℕ∞) :
    (k : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < k then 1 else 0 := by
  induction k using ENat.recTopCoe with
  | top =>
    simp only [ENat.natCast_lt_top, ite_true, ENat.toENNReal_top]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [tsum_eq_sum (s := range m)]
    · rw [sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => by simp [mem_range.1 hn]]
      simp
    · intro n hn
      simpa using hn

/-- For `t : ℕ∞` and natural numbers `j`, `m`: `j < t - m ↔ j + m < t`. -/
theorem natCast_lt_sub_natCast_iff (t : ℕ∞) (j m : ℕ) :
    (j : ℕ∞) < t - (m : ℕ∞) ↔ ((j + m : ℕ) : ℕ∞) < t := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t =>
    rw [← ENat.natCast_sub, Nat.cast_lt, Nat.cast_lt]
    omega

end ENat

namespace ENNReal

/-- Dropping the first `k` terms of a series in `ℝ≥0∞` is shifting its index by `k`:
`∑' n, (if k ≤ n then g n else 0) = ∑' j, g (j + k)`. -/
theorem tsum_ite_le_eq (g : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' n : ℕ, (if k ≤ n then g n else 0) = ∑' j : ℕ, g (j + k) := by
  rw [← (add_left_injective k).tsum_eq (f := fun n => if k ≤ n then g n else 0)]
  · exact tsum_congr fun j => ite_eq_left (Nat.le_add_left k j)
  · intro n hn
    have hkn : k ≤ n := by
      by_contra h
      exact hn (ite_eq_right h)
    exact ⟨n - k, Nat.sub_add_cancel hkn⟩

/-- A series in `ℝ≥0∞` cut off below `k` is a finite sum:
`∑' n, (if n < k then g n else 0) = ∑ n ∈ range k, g n`. -/
theorem tsum_ite_lt_eq (g : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' n : ℕ, (if n < k then g n else 0) = ∑ n ∈ range k, g n := by
  rw [tsum_eq_sum (s := range k) fun n hn => ite_eq_right (by simpa using hn)]
  exact sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn)

/-- For `0 < c₀` and every real `c`, `ofReal c ≤ ofReal (max 1 (c / c₀)) * ofReal c₀`. -/
theorem ofReal_le_ofReal_max_mul {c₀ : ℝ} (hc₀ : 0 < c₀) (c : ℝ) :
    ENNReal.ofReal c ≤ ENNReal.ofReal (max 1 (c / c₀)) * ENNReal.ofReal c₀ := by
  rw [← ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc c = c / c₀ * c₀ := (div_mul_cancel₀ c hc₀.ne').symm
    _ ≤ max 1 (c / c₀) * c₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀.le

/-- If `f` is continuous at `c₀` with `f c₀ = 1` and `z ≠ ∞`, then
`ofReal (max 1 (f c)) * z` tends to `z` as `c` tends to `c₀`. -/
theorem tendsto_ofReal_max_mul {c₀ : ℝ} {z : ℝ≥0∞} (hz : z ≠ ∞)
    {f : ℝ → ℝ} (hf : ContinuousAt f c₀) (hf₀ : f c₀ = 1) :
    Tendsto (fun c : ℝ => ENNReal.ofReal (max 1 (f c)) * z) (𝓝 c₀) (𝓝 z) := by
  have h1 : ContinuousAt (fun c : ℝ => max 1 (f c)) c₀ := continuousAt_const.max hf
  have := ENNReal.Tendsto.mul_const (b := z)
    (ENNReal.continuous_ofReal.continuousAt.comp h1).tendsto (Or.inr hz)
  simpa [hf₀] using this

end ENNReal
