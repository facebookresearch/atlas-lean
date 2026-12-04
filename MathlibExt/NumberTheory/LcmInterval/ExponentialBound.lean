/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Exponential bound for the interval lcm

An all-indices form, with a constant, of Hanson's exponential bound on the interval lcm,
deduced from the prime number theorem via `Nat.tendsto_log_lcmUpto_div_atTop`.
-/

public section

open Filter Topology

namespace Nat

/-- The least common multiple of `1, …, n` is at most a constant times `3 ^ n`.
The bound includes `n = 0`, where the least common multiple is `1`. -/
theorem lcmUpto_le_mul_pow_three :
    ∃ K : ℝ, ∀ n : ℕ, (Nat.lcmUpto n : ℝ) ≤ K * 3 ^ n := by
  have hlog : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have heventually :=
    (tendsto_order.1 Nat.tendsto_log_lcmUpto_div_atTop).2 _ hlog
  obtain ⟨N, hN⟩ := eventually_atTop.1 (heventually.and (eventually_gt_atTop (0 : ℕ)))
  have hK : (1 : ℝ) ≤ Nat.lcmUpto N := by
    exact_mod_cast Nat.lcmUpto_pos N
  refine ⟨Nat.lcmUpto N, fun n => ?_⟩
  rcases le_total N n with hn | hn
  · obtain ⟨hquot, hpos⟩ := hN n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hlcm : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
    have hpow : (Nat.lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n := by
      apply (Real.log_le_log_iff hlcm (by positivity)).1
      rw [Real.log_pow, mul_comm]
      exact (div_le_iff₀ hn').1 hquot.le
    calc
      (Nat.lcmUpto n : ℝ) ≤ (3 : ℝ) ^ n := hpow
      _ ≤ (Nat.lcmUpto N : ℝ) * 3 ^ n := le_mul_of_one_le_left (by positivity) hK
  · have hfinite : Nat.lcmUpto n ≤ Nat.lcmUpto N :=
      Nat.le_of_dvd (Nat.lcmUpto_pos N) (Nat.lcmUpto_dvd_lcmUpto hn)
    calc
      (Nat.lcmUpto n : ℝ) ≤ Nat.lcmUpto N := by exact_mod_cast hfinite
      _ ≤ (Nat.lcmUpto N : ℝ) * 3 ^ n :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

end Nat
