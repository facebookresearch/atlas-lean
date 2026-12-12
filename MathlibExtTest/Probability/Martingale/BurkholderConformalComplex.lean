/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalComplex

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalComplex`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalComplex

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- The conformal step at `p = 3` with the extremal transform constant `|κ|² = 4/3`. -/
example {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (α β δ κ : ℂ) (hκ : ‖κ‖ ^ 2 = 4 / 3) :
    ∑ j, hessForm 3 x y (stepH α β δ j) (stepK κ α j) ≤ 0 :=
  sum_hessForm_step_nonpos (by norm_num) hx hy α β δ κ (by rw [hκ]; norm_num)

/-- `hessForm` is the second derivative of `U` along a line. -/
example {p : ℝ} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (H K : ℂ) :
    HasDerivAt (deriv fun t : ℝ => bjΦ p ‖x + t * H‖ ‖y + t * K‖) (hessForm p x y H K) 0 :=
  hasDerivAt_deriv_lineU hx hy H K

/-- The step's `Y`-increment is conformal. -/
example : ∑ j, ((1 : ℝ) : ℂ) * stepK 2 1 j ^ 2 = 0 := sum_stepK_sq 2 1

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.radPart_sq_add_angPart_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.radPart_sq_add_angPart_sq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.radPart_sq_sub_angPart_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.radPart_sq_sub_angPart_sq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_angPart_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_angPart_sq_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepK_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_stepK_sq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_norm_stepK_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_norm_stepK_sq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_norm_stepH_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_norm_stepH_sq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_step_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.sum_hessForm_step_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦ

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦa

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_comp_bjΦb

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.normSq_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.normSq_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_norm_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_norm_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_radPart_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_radPart_line

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineU

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineU1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_lineU1

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_deriv_lineU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_deriv_lineU

end MathlibExtTest.BurkholderConformalComplex
