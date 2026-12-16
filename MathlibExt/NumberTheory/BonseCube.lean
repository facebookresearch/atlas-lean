/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BonseInequality

/-!
# Bonse's cubic prime-product inequality

## References

* S. Zhang, [*A new inequality involving primes*](https://arxiv.org/pdf/0908.2943v1#page=1),
  §1, p. 1 (Bonse's second inequality).
-/

namespace MetaMathlibExt

/-- **Bonse's cubic inequality.** If $p_1=2,p_2=3,\ldots$ are the primes in increasing order,
then $p_{n+1}^3<\prod_{i=1}^n p_i$ for every integer $n\ge5$.

Source: S. Zhang, [*A new inequality involving primes*](https://arxiv.org/pdf/0908.2943v1#page=1),
§1, p. 1, the second inequality attributed to Bonse. -/
public theorem bonse_cube_lt_prod {n : ℕ} (hn : 5 ≤ n) :
    (Nat.nth Prime n) ^ 3 < ∏ i ∈ Finset.range n, Nat.nth Prime i := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [bonse_nth_five]
    have h : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ ↦ propext Nat.prime_iff.symm
    rw [h]
    norm_num [Finset.prod_range_succ]
  | succ k hk ih =>
    have h8 : 8 ≤ Nat.nth Prime k := by
      have h := (Nat.nth_strictMono (p := Prime) bonse_primes_infinite).monotone hk
      rw [bonse_nth_five] at h; omega
    calc
      (Nat.nth Prime (k + 1)) ^ 3 < (2 * Nat.nth Prime k) ^ 3 :=
        Nat.pow_lt_pow_left (bonse_nth_succ_lt k) (by decide)
      _ = 8 * (Nat.nth Prime k) ^ 3 := by ring
      _ ≤ Nat.nth Prime k * (Nat.nth Prime k) ^ 3 := Nat.mul_le_mul_right _ h8
      _ < Nat.nth Prime k * ∏ i ∈ Finset.range k, Nat.nth Prime i :=
        Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = _ := by rw [Finset.prod_range_succ, mul_comm]

end MetaMathlibExt
