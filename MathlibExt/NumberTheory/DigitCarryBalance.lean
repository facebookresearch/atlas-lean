/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Digit sums under addition and multiplication

A carry into position $i+1$ occurs precisely when the two lower blocks overflow $b^{i+1}$.
Summing the quotient identity for each cut counts all carries, including propagated ones.
The resulting subadditivity bound applies to the partial products in long multiplication.

## References

* Y. Hosten, É. Janvresse and T. de la Rue, *A central limit theorem for the variation of the
  sum of digits*, (2), p. 2, [arXiv:2111.05030v2](https://arxiv.org/abs/2111.05030v2).
* K. G. Hare, S. Laishram and T. Stoll, *Stolarsky's conjecture and the sum of digits of
  polynomial values*, Proposition 2.2, (7)–(8), manuscript p. 5,
  <https://hal.science/hal-01278726/file/paper1.pdf>.
-/

namespace Nat

open Finset

/-- **Addition carries.** For base $b\ge2$, count the positive digit positions $j$ into which
adding $m,n$ carries: their residues modulo $b^j$ sum to at least $b^j$.

Source: Y. Hosten, É. Janvresse and T. de la Rue, *A central limit theorem for the variation
of the sum of digits*, (2), p. 2, [arXiv:2111.05030v2](https://arxiv.org/abs/2111.05030v2);
the finite residue test records the usual digitwise carries. -/
@[expose] public def digitCarryCount (b m n : ℕ) : ℕ :=
  ((range ((b.log (m + n)).succ)).filter (fun i ↦
    b ^ (i + 1) ≤ m % b ^ (i + 1) + n % b ^ (i + 1))).card

private lemma digit_balance {b n L : ℕ} (hb : 1 < b) (hL : b.log n < L) :
    (b.digits n).sum + (b - 1) * ∑ i ∈ range L, n / b ^ (i + 1) = n := by
  have he : (∑ i ∈ range ((b.log n).succ), n / b ^ (i + 1)) = ∑ i ∈ range L, n / b ^ (i + 1) := by
    apply sum_subset_zero_on_sdiff (range_mono (by omega))
    · intro i hi
      have hh := (mem_sdiff.mp hi).2
      have hlt : (b.log n).succ ≤ i + 1 := by simp only [mem_range] at hh; omega
      apply div_eq_of_lt ((lt_pow_succ_log_self hb n).trans_le ?_)
      exact Nat.pow_le_pow_right (by omega) hlt
    · intro _ _; rfl
  rw [← he, sub_one_mul_sum_log_div_pow_eq_sub_sum_digits]
  have := digit_sum_le b n; omega

/-- **Digit sum of an addition.** In every base $b\ge2$, the two input digit sums equal the
digit sum of the result plus $(b-1)$ times the number of carries.

Source: Y. Hosten, É. Janvresse and T. de la Rue, *A central limit theorem for the variation
of the sum of digits*, (2), p. 2, [arXiv:2111.05030v2](https://arxiv.org/abs/2111.05030v2). -/
public theorem sum_digits_add_carries {b : ℕ} (hb : 1 < b) (m n : ℕ) :
    (b.digits (m + n)).sum + (b - 1) * digitCarryCount b m n =
      (b.digits m).sum + (b.digits n).sum := by
  let L := (b.log (m + n)).succ
  have h₁ := digit_balance (n := m) (L := L) hb (by
    dsimp [L]; have := log_mono_right (b := b) (Nat.le_add_right m n); omega)
  have h₂ := digit_balance (n := n) (L := L) hb (by
    dsimp [L]; have := log_mono_right (b := b) (Nat.le_add_left n m); omega)
  have h₃ := digit_balance (n := m + n) (L := L) hb (lt_succ_self _)
  have he : (∑ i ∈ range L, (m + n) / b ^ (i + 1)) =
      (∑ i ∈ range L, m / b ^ (i + 1)) + (∑ i ∈ range L, n / b ^ (i + 1)) +
        digitCarryCount b m n := by
    simp only [Nat.add_div (pow_pos (by omega : 0 < b) _), sum_add_distrib,
      sum_boole, Nat.cast_id, digitCarryCount, L]
  rw [he, Nat.mul_add, Nat.mul_add] at h₃; omega

/-- **Digit-sum subadditivity.** For base $b\ge2$, the digit sum of $m+n$ is at most the sum
of the two separate digit sums.

Source: K. G. Hare, S. Laishram and T. Stoll, *Stolarsky's conjecture and the sum of digits of
polynomial values*, Proposition 2.2 (7), p. 5 of the manuscript,
<https://hal.science/hal-01278726/file/paper1.pdf>. -/
public theorem sum_digits_add_le {b : ℕ} (hb : 1 < b) (m n : ℕ) :
    (b.digits (m + n)).sum ≤ (b.digits m).sum + (b.digits n).sum := by
  have := sum_digits_add_carries hb m n; omega

private lemma repeat_bound {b : ℕ} (hb : 1 < b) (a k : ℕ) :
    (b.digits (a * k)).sum ≤ k * (b.digits a).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.succ_mul]
    exact (sum_digits_add_le hb _ _).trans (Nat.add_le_add_right ih _)

/-- **Digit-sum submultiplicativity.** In any base $b\ge2$ and for all $m,n\ge0$, the digit
sum of $mn$ is at most the product of the digit sums of $m$ and $n$.

Source: K. G. Hare, S. Laishram and T. Stoll, *Stolarsky's conjecture and the sum of digits of
polynomial values*, Proposition 2.2, (8), manuscript p. 5,
<https://hal.science/hal-01278726/file/paper1.pdf>. -/
public theorem sum_digits_mul_le {b : ℕ} (hb : 1 < b) (m n : ℕ) :
    (b.digits (m * n)).sum ≤ (b.digits m).sum * (b.digits n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · simp [hz]
    have h₁ := repeat_bound hb m (n % b)
    have h₂ := ih (n / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hb)
    have hshift : (b.digits (b * (m * (n / b)))).sum = (b.digits (m * (n / b))).sum := by
      rcases Nat.eq_zero_or_pos (m * (n / b)) with H | H
      · simp [H]
      · simp [digits_base_mul hb H]
    have he : m * n = m * (n % b) + b * (m * (n / b)) := by
      calc m * n = m * (n % b + b * (n / b)) := congrArg (m * ·) (Nat.mod_add_div ..).symm
           _ = _ := by ring
    rw [he, digits_def' (n := n) hb (Nat.pos_of_ne_zero hz), List.sum_cons, Nat.mul_add]
    apply (sum_digits_add_le hb _ _).trans
    rw [hshift, Nat.mul_comm (b.digits m).sum (n % b)]
    exact Nat.add_le_add h₁ h₂

end Nat
