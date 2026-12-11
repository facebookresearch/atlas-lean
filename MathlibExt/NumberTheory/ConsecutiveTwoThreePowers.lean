/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod

/-!
# Consecutive powers of two and three

The proof separates the two possible orderings. Large powers of two force incompatible
residues first modulo eight, or else modulo sixteen and five.

## References

* Keith Conrad, *Orders of units in modular arithmetic*, Theorem 4.1, p. 5,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf>.
-/

namespace MathlibExt.NumberTheory

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **The only consecutive powers of two and three.**
For nonnegative exponents $m,n$, the integers $2^m$ and $3^n$ are consecutive exactly when
the increasing pair is $(1,2)$, $(2,3)$, $(3,4)$ or $(8,9)$. The exponent zero is allowed.

Source: Keith Conrad, *Orders of units in modular arithmetic*, Theorem 4.1, p. 5,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf>. -/
public theorem consecutive_two_three_powers (m n : ℕ) :
    (2 ^ m + 1 = 3 ^ n ∨ 3 ^ n + 1 = 2 ^ m) ↔
      (m,n) = (1,0) ∨ (m,n) = (1,1) ∨ (m,n) = (2,1) ∨ (m,n) = (3,2) := by
  constructor
  · intro h
    have hm : m < 4 := by
      by_contra! H
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le H
      rcases h with h|h
      · have h16 : (3:ZMod 16)^n = 1 := by
          have eq := congrArg (fun z : ℕ ↦ (z:ZMod 16)) h
          push_cast at eq
          rw [pow_add,show (2:ZMod 16)^4=0 by decide,zero_mul,zero_add] at eq; exact eq.symm
        have cyc : (3:ZMod 16)^n = 3^(n%4) := by
          conv_lhs => rw [← Nat.mod_add_div n 4,pow_add,pow_mul]
          rw [show (3:ZMod 16)^4=1 by decide,one_pow,mul_one]
        have ht : n%4=0 := by
          rw [cyc] at h16; have := Nat.mod_lt n (by decide : 0<4)
          have Ht : ∀ j : Fin 4, (3:ZMod 16)^j.val=1 → j.val=0 := by decide
          exact Ht ⟨_,this⟩ h16
        have h5 : (3:ZMod 5)^n=1 := by
          conv_lhs => rw [← Nat.mod_add_div n 4,pow_add,pow_mul,ht]
          rw [show (3:ZMod 5)^4=1 by decide,one_pow,pow_zero,mul_one]
        have eq := congrArg (fun z : ℕ ↦ (z:ZMod 5)) h
        push_cast at eq; rw [h5] at eq
        exact (pow_ne_zero (4+k) (by decide : (2:ZMod 5) ≠ 0)) (by linear_combination eq)
      · have eq := congrArg (fun z : ℕ ↦ (z:ZMod 8)) h
        push_cast at eq; rw [pow_add,show (2:ZMod 8)^4=0 by decide,zero_mul] at eq
        have cyc : (3:ZMod 8)^n = 3^(n%2) := by
          conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
          rw [show (3:ZMod 8)^2=1 by decide,one_pow,mul_one]
        rw [cyc] at eq; have := Nat.mod_lt n (by decide : 0<2)
        have Ht : ∀ j : Fin 2, (3:ZMod 8)^j.val+1 ≠ 0 := by decide
        exact Ht ⟨_,this⟩ eq
    have hn : n < 3 := by
      by_contra! H; have le := Nat.pow_le_pow_right (by decide : 0<3) H
      interval_cases m <;> norm_num at h le <;> omega
    interval_cases m <;> interval_cases n <;> norm_num at *
  · rintro (h|h|h|h) <;> cases h <;> decide

end MathlibExt.NumberTheory
