/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalTail

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalTail`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalTail

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- At time `T = 1` with squared amplitudes at most `2`, started at the origin, the walk and the
walk stopped at the exit of the ball of radius `10` are within `4/100` in mean square, for
every step size. -/
example (S : ConfScheme) (h : ℝ) (hA : ∀ σ, S.ampSq σ ≤ 2) (N : ℕ) (hT : N * h ^ 2 = 1) :
    pathAvg N (S.sqDist h 10 (0, 0)) ≤ 4 / 100 := by
  have := pathAvg_sqDist_le_time S h (by norm_num : (0 : ℝ) < 10) (0, 0) hA N 1 hT
  simp only [sqNorm, norm_zero] at this
  norm_num at this ⊢
  linarith

/-- The exit probability from the ball of radius `10` at time `T = 1`, started at the origin
with squared amplitudes at most `2`, is at most `2/100`. -/
example (S : ConfScheme) (h : ℝ) (hA : ∀ σ, S.ampSq σ ≤ 2) (N : ℕ) (hT : N * h ^ 2 = 1) :
    pathAvg N (S.dead h 10 (0, 0)) ≤ 2 / 100 := by
  have := sq_mul_pathAvg_dead_le S h (by norm_num : (0 : ℝ) ≤ 10) (0, 0) (by norm_num)
    (fun σ _ => hA σ) N
  rw [show (N : ℝ) * (h ^ 2 * 2) = 2 by rw [← mul_assoc, hT]; ring] at this
  simp only [sqNorm, norm_zero] at this
  norm_num at this
  linarith

/-- One step of the extremal scheme `α = 1`, `β = γ = 0`, `κ² = 4/3` raises the squared norm by
`7/3 · h²` on average. -/
example (h : ℝ) (z : ℂ × ℂ) :
    (∑ j, sqNorm ((ConfScheme.mk 1 0 0 (fun _ => (2 / Real.sqrt 3 : ℝ))).step h [] z j)) / 4 =
      sqNorm z + h ^ 2 * (7 / 3) := by
  rw [ConfScheme.avg_sqNorm_step]
  simp only [ConfScheme.ampSq, Pi.one_apply, Pi.zero_apply, norm_one, norm_zero,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_add

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mul_const

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_le_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_le_of_step

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.avg_norm_sq_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.avg_norm_sq_step

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.avg_sqNorm_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.avg_sqNorm_step

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.not_inBall_of_dead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.not_inBall_of_dead

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_cons_of_dead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_cons_of_dead

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.dead_cons_of_dead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.dead_cons_of_dead

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.pathAvg_dead_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.pathAvg_dead_mono

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.sq_mul_dead_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.sq_mul_dead_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqNorm_stopped_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqNorm_stopped_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sq_mul_pathAvg_dead_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sq_mul_pathAvg_dead_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.avg_sqDist_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.avg_sqDist_step

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqDist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqDist_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqDist_le_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_sqDist_le_time

end MathlibExtTest.BurkholderConformalTail
