/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.PseudoFirstOrderSorption

/-!
# Checks for Lagergren sorption

For equilibrium uptake `6` and rate constant `2`, the initial uptake is `0`, and after
`log 2 / 2` time units the uptake and remaining capacity are both `3`. The differential
law gives slopes `12` initially and `6` at half capacity. A final check separates the
total real-valued formula from its physical interpretation at nonnegative times.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.PseudoFirstOrderSorption

private theorem origin : pfoUptake 6 2 0 = 0 := by simp [pfoUptake]

-- Evaluate the closed form directly, independently of the half-time theorem.
private theorem halfCapacity : pfoUptake 6 2 (Real.log 2 / 2) = 3 := by
  rw [pfoUptake, neg_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_neg,
    Real.exp_log two_pos]
  norm_num

private theorem plotAtOne : Real.log (6 - pfoUptake 6 2 1) = Real.log 6 - 2 := by
  simpa using log_sub_pfoUptake (k₁ := 2) (t := 1) (by norm_num : (0 : ℝ) < 6)

-- Read the uptake back from the log plot, without substituting the exponential solution.
private theorem fromPlot : 3 = pfoUptake 6 2 (Real.log 2 / 2) := by
  apply (eq_pfoUptake_iff_log (by norm_num) (by norm_num)).mpr
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

private theorem initialRate : HasDerivAt (pfoUptake 6 2) 12 0 := by
  convert hasDerivAt_pfoUptake_zero 6 2 using 1
  norm_num

private theorem rateAtHalfCapacity : HasDerivAt (pfoUptake 6 2) 6 (Real.log 2 / 2) := by
  have h := hasDerivAt_pfoUptake 6 2 (Real.log 2 / 2)
  rw [halfCapacity] at h
  norm_num at h
  exact h

-- Before zero this extension stays at zero: its initial left slope does not match the right one.
private theorem causalHalfTime :
    (fun t : ℝ ↦ if 0 ≤ t then pfoUptake 6 2 t else 0) (Real.log 2 / 2) = 3 := by
  let q (t : ℝ) := if 0 ≤ t then pfoUptake 6 2 t else 0
  have h : Set.EqOn q (pfoUptake 6 2) (Set.Ici 0) := by
    apply pfoUptake_uniqueWithin (by simp [q])
    intro t ht
    rw [show q t = pfoUptake 6 2 t by simp [q, ht]]
    exact (hasDerivAt_pfoUptake 6 2 t).hasDerivWithinAt.congr_of_mem
      (fun s hs ↦ ite_eq_left (show 0 ≤ s from hs)) ht
  exact (h (show 0 ≤ Real.log 2 / 2 from div_nonneg (Real.log_nonneg (by norm_num)) two_pos.le)).trans
    halfCapacity

private theorem unitlessHalfCapacity : Real.log (1 - pfoUptake 6 2 (Real.log 2 / 2) / 6) =
    -Real.log 2 := by
  rw [log_one_sub_pfoUptake_div (by norm_num : (0 : ℝ) < 6), neg_mul,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem negativeTime : pfoUptake 6 2 (-1) < 0 := by
  simpa using strictMono_pfoUptake (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (-1 : ℝ) < 0)

end Domains.Chemistry.Kinetics.PseudoFirstOrderSorption
