/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalStep

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalStep`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalStep

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- The conformal step at `p = 3` with the extremal transform constant `|κ|² = 4/3`: for every
`ε > 0` there is a step size below which one step raises the average of `U_η` by `≤ ε h²/2`,
uniformly on the ball of radius `10`, including the kink points `x = 0`, `y = 0` of `U`. -/
example (η : ℝ) (hη : η ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y α β γ κ : ℂ), ‖x‖ ≤ 10 → ‖y‖ ≤ 10 → ‖α‖ + ‖β‖ + ‖γ‖ ≤ 10 →
      ‖κ‖ * ‖α‖ ≤ 10 → ‖κ‖ ^ 2 = 4 / 3 → ∀ h : ℝ, |h| ≤ δ →
        (∑ j, smoothU 3 η (x + h * stepH α β γ j) (y + h * stepK κ α j)) / 4 ≤
          smoothU 3 η x y + ε * h ^ 2 / 2 := by
  obtain ⟨δ, hδ, h⟩ := sum_smoothU_step_le (p := 3) (by norm_num) hη 10 hε
  exact ⟨δ, hδ, fun x y α β γ κ hx hy hH hK hκ => h x y α β γ κ hx hy hH hK (by rw [hκ]; norm_num)⟩

/-- The one-sided Taylor bound on `t²` (with `c = g'' = 2`), where it is an equality. -/
example : (1 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2 + 2 * 0 + 2 / 2 :=
  taylor_two_le (g := fun t : ℝ => t ^ 2) (g1 := fun t => 2 * t) (g2 := fun _ => 2)
    (fun t => by simpa using hasDerivAt_pow 2 t)
    (fun t => by simpa using (hasDerivAt_id t).const_mul 2) (fun _ _ => le_rfl)

/-- `hessFormη` is quadratic in the direction. -/
example (p η : ℝ) (x y H K : ℂ) :
    hessFormη p η x y (2 * H) (2 * K) = 4 * hessFormη p η x y H K := by
  have := hessFormη_smul p η x y H K 2
  push_cast at this
  rw [this]; norm_num

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.taylor_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.taylor_two_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.continuous_smoothNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.continuous_smoothNorm

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.continuous_hessFormη' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.continuous_hessFormη

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.radη_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.radη_mul

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hessFormη_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hessFormη_smul

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hessFormη_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hessFormη_unif

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_radη' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_radη

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_lineUη1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_lineUη1_zero

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_smoothU_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_smoothU_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepH

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepK

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepDir

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepH_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_stepK

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_smoothU_step_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_smoothU_step_le

end MathlibExtTest.BurkholderConformalStep
