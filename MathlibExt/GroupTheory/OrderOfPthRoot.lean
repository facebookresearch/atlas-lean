/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Orders of `p`-th roots

If `b ^ p = a` for a prime `p` dividing `orderOf a`, then `orderOf b = p * orderOf a`.
With `orderOf`, an element of infinite order has `orderOf = 0`, in which case both `a` and `b`
have infinite order and the identity holds as `0 = p * 0`.

## Main declarations

* `orderOf_eq_prime_mul_of_pow_eq_of_dvd`
-/

@[expose] public section

/-- If `b ^ p = a`, `p` is prime and `p ∣ orderOf a`, then `orderOf b = p * orderOf a`.
With `orderOf`, an element of infinite order has `orderOf = 0`, so when `a` has infinite order
both sides are `0`. -/
theorem orderOf_eq_prime_mul_of_pow_eq_of_dvd {G : Type*} [Group G] (a b : G) (p : ℕ)
    (hp : Nat.Prime p)
    (hba : b ^ p = a) (hpa : p ∣ orderOf a) :
    orderOf b = p * orderOf a := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hord : orderOf a = orderOf b / Nat.gcd (orderOf b) p := by
    rw [← hba, orderOf_pow' _ hp0]
  have hdvd : p ∣ orderOf b := by
    by_contra h
    have hcop : Nat.Coprime p (orderOf b) := hp.coprime_iff_not_dvd.mpr h
    have hcop' : Nat.Coprime (orderOf b) p := hcop.symm
    rw [hcop'.gcd_eq_one, Nat.div_one] at hord
    exact h (hord ▸ hpa)
  rw [Nat.gcd_eq_right hdvd] at hord
  exact Nat.eq_mul_of_div_eq_right hdvd hord.symm
