/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Consolidating two affine purchases with activation charges

Split a total amount between two already available purchases. If both quantities are
positive, moving everything to the side with the lower marginal cost does not increase
the variable charge. Activation fees are charged only on positive purchases. A fixed
nonnegative baseline purchase on the first side may already incur its activation fee.
-/

@[expose] public section
namespace FixedCharge
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **A setup fee applies exactly to a strictly positive purchase.**

Source: fixed-charge cost convention for finite lot sizing. -/
def fee (k x : K) := if 0 < x then k else 0

/-- **Endpoint exchange for two purchases.** Keep a mandatory baseline `d` on the
first side. Extra stock `s` from that side and a purchase `q` on the second side can
be consolidated onto one side without increasing the sum of setup and variable costs.
The zero cases matter: moving onto an inactive purchase might otherwise incur a new fee.

Source: direct two-direction fixed-charge exchange proved here. -/
theorem exchange {d s q k l a b : K} (hd : 0 ≤ d) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    fee k (d+s+q) + a*(s+q) ≤ fee k (d+s) + a*s + fee l q + b*q ∨
    fee k d + fee l (s+q) + b*(s+q) ≤ fee k (d+s) + a*s + fee l q + b*q := by
  by_cases sz : s = 0
  · subst s; right; simp [add_assoc]
  by_cases qz : q = 0
  · subst q; left; simp [fee]
  have sp : 0 < s := lt_of_le_of_ne hs (Ne.symm sz)
  have qp : 0 < q := lt_of_le_of_ne hq (Ne.symm qz)
  have ds := add_pos_of_nonneg_of_pos hd sp
  by_cases cheap : a ≤ b
  · left; simp only [fee,ite_eq_left ds,ite_eq_left qp,ite_eq_left (add_pos ds qp),mul_add]
    linarith [mul_le_mul_of_nonneg_right cheap hq]
  · right; have shift := mul_le_mul_of_nonneg_right (le_of_not_ge cheap) hs
    simp only [fee,ite_eq_left ds,ite_eq_left qp,ite_eq_left (add_pos sp qp),mul_add]
    split <;> linarith

end FixedCharge
