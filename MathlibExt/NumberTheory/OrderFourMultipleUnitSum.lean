/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Opposite pairs among units with order divisible by four

A unit and its negative have the same square. When the original order is divisible by four,
this square has even order; both square roots consequently have twice that order. In the
residue ring their sum is zero, even when the characteristic is not odd.

## References

* H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
  Theorem 1.6(3), pp. 2 and 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1).
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Order of the negative of a unit.** If a unit modulo $m$ has order divisible by four,
its negative has the same order.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
proof of Theorem 1.6(3), p. 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1). -/
public theorem orderOf_neg_unit_of_four_dvd {m : ℕ} [NeZero m] {x : (ZMod m)ˣ}
    (hd : 4 ∣ orderOf x) : orderOf (-x) = orderOf x := by
  obtain ⟨k, hk⟩ := hd
  have hs : (-x)^2 = x^2 := by simp
  have ho := congrArg orderOf hs
  rw [orderOf_pow, orderOf_pow, hk] at ho
  have hg : Nat.gcd (4*k) 2 = 2 := Nat.gcd_eq_right (by omega)
  rw [hg] at ho
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right (orderOf (-x)) 2) with h | h
  · rw [h, Nat.div_one] at ho
    have hh : 2 ∣ orderOf (-x) := by omega
    rw [Nat.gcd_eq_right hh] at h; contradiction
  · rw [h] at ho
    have hh := Nat.gcd_dvd_left (orderOf (-x)) 2
    rw [h] at hh; omega

/-- **Cancellation at orders divisible by four.** For $m>2$ and $4\mid d$, the sum modulo
$m$ of all unit residue classes of order $d$ is zero. No primitive root modulo $m$ is required.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.6(3), pp. 2 and 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1). -/
public theorem sum_units_of_four_dvd_order {m d : ℕ} [NeZero m] (hm : 2 < m) (hd : 4 ∣ d) :
    ∑ x ∈ univ.filter (fun x : (ZMod m)ˣ ↦ orderOf x = d), (x : ZMod m) = 0 := by
  classical
  have hn : (-1 : (ZMod m)ˣ) ≠ 1 := by
    intro H
    have h1 : (-1 : ZMod m) = 1 := congrArg Units.val H
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination -h1
    have hh := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega
  refine sum_involution (fun x _ ↦ -x) (fun x _ ↦ by simp) ?_ ?_ (fun x _ ↦ neg_neg x)
  · intro x _ _ H
    apply hn
    exact mul_right_cancel (show (-1 : (ZMod m)ˣ)*x = 1*x by simpa using H)
  · intro x hx
    have he := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (orderOf_neg_unit_of_four_dvd (he.symm ▸ hd)).trans he⟩

end MathlibExt.NumberTheory
