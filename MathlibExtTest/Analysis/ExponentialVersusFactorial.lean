/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ExponentialVersusFactorial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Consecutive-height normalization tests

## Main results

* `MathlibExtTest.Analysis.ExponentialVersusFactorial.two_to_three` extracts
  consecutive-height representations of towers of two in base three.
* `MathlibExtTest.Analysis.ExponentialVersusFactorial.three_to_two` extracts
  consecutive-height representations of towers of three in base two.

Both tests retain convergence and strict bounds on both seeds.
-/

namespace MathlibExtTest.Analysis.ExponentialVersusFactorial

open MetaMathlibExt Real Filter Topology

private theorem threshold_lt_two : Real.exp (1 / Real.exp 1) < 2 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mp
  have h1 : (1 : ℝ) / Real.exp 1 < 1 / 2.7182818283 :=
    one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_d9
  have h2 : (1 : ℝ) / 2.7182818283 < 0.6931471803 := by norm_num
  linarith [Real.log_two_gt_d9]

/-- `MathlibExtTest.Analysis.ExponentialVersusFactorial.two_to_three` normalizes towers
of two in base three at two consecutive heights using a convergent seed sequence. -/
public theorem two_to_three :
    ∃ N m : ℕ, ∃ c : ℕ → ℝ, ∃ L : ℝ, Tendsto c atTop (𝓝 L) ∧
      1 < c N ∧ c N < 3 ∧ 1 < c (N + 1) ∧ c (N + 1) < 3 ∧
      (fun x : ℝ => 2 ^ x)^[N] 1 = (fun x : ℝ => 3 ^ x)^[m] (c N) ∧
      (fun x : ℝ => 2 ^ x)^[N + 1] 1 = (fun x : ℝ => 3 ^ x)^[m + 1] (c (N + 1)) := by
  obtain ⟨N, k, c, ⟨L, hL⟩, h⟩ := exists_tetration_eq_iterate_rpow_eventually
    threshold_lt_two (threshold_lt_two.trans (by norm_num : (2 : ℝ) < 3))
    (by norm_num : (2 : ℝ) ≠ 3)
  obtain ⟨hN, h10, hb0, heq0⟩ := h N le_rfl
  obtain ⟨_, h11, hb1, heq1⟩ := h (N + 1) (by omega)
  let m := ((N : ℤ) + k).toNat
  have hm : (((N + 1 : ℕ) : ℤ) + k).toNat = m + 1 := by
    dsimp only [m]
    omega
  refine ⟨N, m, c, L, hL, h10, hb0, h11, hb1, heq0, ?_⟩
  simpa only [hm] using heq1

/-- `MathlibExtTest.Analysis.ExponentialVersusFactorial.three_to_two` normalizes towers
of three in base two at two consecutive heights using a convergent seed sequence. -/
public theorem three_to_two :
    ∃ N m : ℕ, ∃ c : ℕ → ℝ, ∃ L : ℝ, Tendsto c atTop (𝓝 L) ∧
      1 < c N ∧ c N < 2 ∧ 1 < c (N + 1) ∧ c (N + 1) < 2 ∧
      (fun x : ℝ => 3 ^ x)^[N] 1 = (fun x : ℝ => 2 ^ x)^[m] (c N) ∧
      (fun x : ℝ => 3 ^ x)^[N + 1] 1 = (fun x : ℝ => 2 ^ x)^[m + 1] (c (N + 1)) := by
  obtain ⟨N, k, c, ⟨L, hL⟩, h⟩ := exists_tetration_eq_iterate_rpow_eventually
    (threshold_lt_two.trans (by norm_num : (2 : ℝ) < 3)) threshold_lt_two
    (by norm_num : (3 : ℝ) ≠ 2)
  obtain ⟨hN, h10, hb0, heq0⟩ := h N le_rfl
  obtain ⟨_, h11, hb1, heq1⟩ := h (N + 1) (by omega)
  let m := ((N : ℤ) + k).toNat
  have hm : (((N + 1 : ℕ) : ℤ) + k).toNat = m + 1 := by
    dsimp only [m]
    omega
  refine ⟨N, m, c, L, hL, h10, hb0, h11, hb1, heq0, ?_⟩
  simpa only [hm] using heq1

end MathlibExtTest.Analysis.ExponentialVersusFactorial
