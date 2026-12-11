/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Prouhet's digit-sum partition

Split an integer as $bq+j$, with $j$ its low digit. In $(bq+j)^e$ the lower powers of $q$
have equal sums by induction. The leading power has coefficient independent of $j$, and
as $j$ runs over the digits the translated class runs through every residue exactly once.

## References

* H. D. Nguyen, *A new proof of the Prouhet-Tarry-Escott problem*, Theorem 3, p. 5,
  [arXiv:1411.6168v1](https://arxiv.org/abs/1411.6168v1).
-/

namespace Nat

open Finset

private def weight (b N e : ℕ) (r : ZMod b) : ℕ :=
  ∑ q ∈ range N, if ((b.digits q).sum : ZMod b) = r then q ^ e else 0

private lemma blocks (f : ℕ → ℕ) (N b : ℕ) :
    ∑ n ∈ range (N * b), f n = ∑ j ∈ range b, ∑ q ∈ range N, f (b * q + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [succ_mul, sum_range_add, ih]
    simp only [sum_range_succ (n := N), sum_add_distrib, mul_comm b N]

private lemma binomial (b q j e : ℕ) : (b * q + j) ^ e = b ^ e * q ^ e +
    ∑ l ∈ range e, (b ^ l * j ^ (e - l) * e.choose l) * q ^ l := by
  rw [add_pow, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, choose_self, Nat.cast_id, mul_pow]
  rw [add_comm]; congr 1; apply sum_congr rfl; intro l _; ring

private lemma masked_binomial (b N j e : ℕ) [NeZero b] (r : ZMod b) :
    (∑ q ∈ range N, if ((b.digits q).sum : ZMod b) = r then (b * q + j) ^ e else 0) =
      b ^ e * weight b N e r +
        ∑ l ∈ range e, (b ^ l * j ^ (e - l) * e.choose l) * weight b N l r := by
  simp only [weight, mul_sum]
  rw [sum_comm (s := range e) (t := range N), ← sum_add_distrib]
  apply sum_congr rfl; intro q _
  by_cases h : ((b.digits q).sum : ZMod b) = r
  · simpa only [h, ite_true] using binomial b q j e
  · simp only [h, ite_false, mul_zero, sum_const_zero, add_zero]

private lemma total (b N e : ℕ) [NeZero b] (r : ZMod b) :
    (∑ j ∈ range b, weight b N e (r - j)) = ∑ q ∈ range N, q ^ e := by
  unfold weight; rw [sum_comm]; apply sum_congr rfl; intro q _
  let s : ZMod b := (b.digits q).sum
  let j₀ := (r - s).val
  have he (j : ℕ) (hj : j < b) : s = r - j ↔ j = j₀ := by
    change s = r - j ↔ j = (r - s).val
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]
    constructor
    · intro h; simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hj] using congrArg ZMod.val h
    · rintro rfl; exact ZMod.natCast_zmod_val _
  change (∑ j ∈ range b, if s = r - j then q ^ e else 0) = _
  calc _ = ∑ j ∈ range b, if j = j₀ then q ^ e else 0 := by
           apply sum_congr rfl; intro j hj; simp only [he j (mem_range.mp hj)]
       _ = _ := by simp [j₀, (r - s).val_lt]

private lemma step (b : ℕ) [NeZero b] (hb : 1 < b) (k e : ℕ) (r : ZMod b) :
    weight b (b ^ (k + 1)) e r = b ^ e * (∑ q ∈ range (b ^ k), q ^ e) +
      ∑ j ∈ range b, ∑ l ∈ range e,
        (b ^ l * j ^ (e - l) * e.choose l) * weight b (b ^ k) l (r - j) := by
  conv_lhs => unfold weight; rw [pow_succ, blocks]
  have hinner (j : ℕ) (hj : j < b) :
      (∑ q ∈ range (b ^ k),
        if ((b.digits (b * q + j)).sum : ZMod b) = r then (b * q + j) ^ e else 0) =
      b ^ e * weight b (b ^ k) e (r - j) +
        ∑ l ∈ range e, (b ^ l * j ^ (e - l) * e.choose l) * weight b (b ^ k) l (r - j) := by
    rw [← masked_binomial]; apply sum_congr rfl; intro q _
    have hd : (b.digits (b * q + j)).sum = j + (b.digits q).sum := by
      rw [add_comm]; by_cases hz : j ≠ 0 ∨ q ≠ 0
      · simp [digits_add b hb j q hj hz]
      · push Not at hz; simp [hz.1,hz.2]
    simp only [hd, Nat.cast_add, add_comm (j : ZMod b), ← eq_sub_iff_add_eq]
  calc _ = ∑ j ∈ range b, (b ^ e * weight b (b ^ k) e (r - j) +
             ∑ l ∈ range e, (b ^ l * j ^ (e - l) * e.choose l) * weight b (b ^ k) l (r - j)) :=
               sum_congr rfl fun j hj ↦ hinner j (mem_range.mp hj)
       _ = _ := by rw [sum_add_distrib, ← mul_sum, total]

/-- **Prouhet's equal-power partition.** Partition $0\le n<b^k$ by the residue of the base-$b$
digit sum modulo $b$, where $b\ge2$. For each $e<k$, the sums of $n^e$ over any two classes
are equal, including $e=0$ where these sums are the cardinalities.

Source: H. D. Nguyen, *A new proof of the Prouhet-Tarry-Escott problem*, Theorem 3, p. 5,
[arXiv:1411.6168v1](https://arxiv.org/abs/1411.6168v1), for $k\ge2$.
The case $k=1$ is also proved here. -/
public theorem prouhet_digit_sum_equal_powers {b : ℕ} (hb : 1 < b) (k e : ℕ) (he : e < k)
    (r s : ZMod b) :
    (∑ n ∈ (range (b ^ k)).filter (fun n ↦ ((b.digits n).sum : ZMod b) = r), n ^ e) =
      ∑ n ∈ (range (b ^ k)).filter (fun n ↦ ((b.digits n).sum : ZMod b) = s), n ^ e := by
  classical
  have : NeZero b := ⟨by omega⟩
  simp only [sum_filter]
  change weight b (b ^ k) e r = weight b (b ^ k) e s
  induction k generalizing e r s with
  | zero => omega
  | succ k ih =>
    rw [step b hb k e r, step b hb k e s]
    congr 1; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l hl
    rw [ih l (by have := mem_range.mp hl; omega) (r - j) (s - j)]

end Nat
