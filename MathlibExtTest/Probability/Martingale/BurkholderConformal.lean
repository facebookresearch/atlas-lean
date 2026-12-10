/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformal

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformal`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformal

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- The BJ second-order inequality at `p = 3`, an interior point, a correlated increment. -/
example : conformalForm 3 1 2 4 1 (-2) 1 ≤ 0 :=
  conformalForm_nonpos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- The general statement, as used by the discrete scheme. -/
example {p a b X Y m s : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (hX : 0 ≤ X) (hs : 0 ≤ s)
    (hm : m ^ 2 ≤ X * s) (hsub : p * s ≤ (p - 1) * (X + Y)) : conformalForm p a b X Y m s ≤ 0 :=
  conformalForm_nonpos hp ha hb hX hs hm hsub

/-- Sharpness of the subordination constant on the axis `a = 0`. -/
example : conformalForm 3 0 1 (3 / (3 - 1) * 2) 0 0 2 = 0 :=
  conformalForm_axis (by norm_num) (by norm_num)

/-- The closed forms are the derivatives of `Φ`. -/
example {p a b : ℝ} (ht : 0 < a + b) :
    HasDerivAt (fun b => bjΦb p a b) (bjΦbb p a b) b := hasDerivAt_bjΦb_b ht

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_two_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_two_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_one_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.conformalForm_axis

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦ_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦ_a

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦ_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦ_b

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦa_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦa_a

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦa_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦa_b

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦb_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.hasDerivAt_bjΦb_b

end MathlibExtTest.BurkholderConformal
