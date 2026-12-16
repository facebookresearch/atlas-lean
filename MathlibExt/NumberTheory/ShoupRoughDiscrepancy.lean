/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RoughNumbers
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy in the elementary Legendre sieve

Sieving by one further prime subtracts a scaled copy of the old count. The corresponding
Euler product obeys the same subtraction, so each added prime at most doubles the absolute
rounding error. The initial error comes from replacing a real cutoff by its integer part.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
  §10.3.2, Theorem 10.5, p. 318, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

private def survivors (S : Finset ℕ) (N : ℕ) := (Ioc 0 N).filter (fun n ↦ ∀ p ∈ S, ¬p ∣ n)

private lemma remove_prime {p N : ℕ} (S : Finset ℕ) (hp : p.Prime) (hnew : p ∉ S)
    (hs : ∀ q ∈ S, q.Prime) :
    (survivors (insert p S) N).card + (survivors S (N/p)).card = (survivors S N).card := by
  classical
  let U := survivors S N
  have good : survivors (insert p S) N = U.filter (fun n ↦ ¬p ∣ n) := by
    ext n; simp [U, survivors, and_assoc, and_left_comm, and_comm]
  have bad : (survivors S (N/p)).card = (U.filter (fun n ↦ p ∣ n)).card := by
    apply card_bij (fun n _ ↦ p*n)
    · intro n hn; obtain ⟨hN,havoid⟩ := mem_filter.mp hn
      obtain ⟨hn0,hn'⟩ := mem_Ioc.mp hN
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hn0, ?_⟩,?_⟩,
        dvd_mul_right ..⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hn'
      · intro q hq hdiv; rcases (hs q hq).dvd_mul.mp hdiv with h | h
        · exact hnew (((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp h) ▸ hq)
        · exact havoid q hq h
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro a ha; obtain ⟨ha,⟨k,rfl⟩⟩ := mem_filter.mp ha
      obtain ⟨hN,havoid⟩ := mem_filter.mp ha
      obtain ⟨hpos,hle⟩ := mem_Ioc.mp hN
      exact ⟨k, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hle)⟩,
        fun q hq hh ↦ havoid q hq (dvd_mul_of_dvd_right hh p)⟩,rfl⟩
  rw [good,bad,add_comm]; exact card_filter_add_card_filter_not ..

private lemma sieve_bound (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (x : ℝ) (hx : 0 ≤ x) :
    |((survivors S ⌊x⌋₊).card : ℝ) - x*(∏ p ∈ S, (1 - 1/(p : ℝ)))| ≤ 2^S.card := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    simp only [survivors, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true_of_mem,
      Nat.card_Ioc, Nat.sub_zero, prod_empty, mul_one, card_empty, pow_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]; linarith [Nat.lt_floor_add_one x]
  | insert p S hnew ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' := fun q (h : q ∈ S) ↦ hs q (mem_insert_of_mem h)
    have E := remove_prime (N := ⌊x⌋₊) S hp hnew hs'
    have H : ((survivors (insert p S) ⌊x⌋₊).card : ℝ) =
        (survivors S ⌊x⌋₊).card - (survivors S ⌊x / p⌋₊).card := by
      rw [Nat.floor_div_natCast, eq_sub_iff_add_eq]; exact_mod_cast E
    rw [H, prod_insert hnew, card_insert_of_notMem hnew, pow_succ]
    let P := ∏ q ∈ S, (1 - 1/(q : ℝ))
    have he (u v : ℝ) : u-v-x*((1-1/p)*P) = (u-x*P)-(v-(x/p)*P) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [ih hs' x hx, ih hs' (x/p) (by positivity)])

open Classical in
/-- **Shoup's rough-number discrepancy.** For nonnegative real $x,y$, count the positive
integers up to $x$ all of whose prime divisors exceed $y$, including one whenever $x\ge1$.
This count differs from $x\prod_{p\le y}(1-1/p)$ by at most $2^{\pi(y)}$.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§10.3.2, Theorem 10.5, p. 318, <https://shoup.net/ntb/ntb-v2.pdf>. -/
public theorem rough_count_euler_discrepancy (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    |(((Ioc 0 ⌊x⌋₊).filter (fun n ↦ n.IsRough ⌊y⌋₊)).card : ℝ) -
      x*(∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1/(p : ℝ)))| ≤ 2^(Nat.primeCounting ⌊y⌋₊) := by
  have he : (Ioc 0 ⌊x⌋₊).filter (fun n ↦ n.IsRough ⌊y⌋₊) = survivors (Nat.primesLE ⌊y⌋₊) ⌊x⌋₊ := by
    apply filter_congr; intro n hn
    have hn0 := (mem_Ioc.mp hn).1
    simp only [Nat.isRough_iff, hn0.ne', ne_eq, not_false_eq_true, true_and, Nat.mem_primesLE]
    constructor
    · rintro h p ⟨hp',hp⟩ hd; exact (Nat.not_lt_of_ge hp') (h p hp hd)
    · intro h p hp hd; by_contra! hh; exact h p ⟨hh,hp⟩ hd
  rw [he, ← Nat.primesLE_card_eq_primeCounting]; exact sieve_bound _
    (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2) x hx

end MathlibExt.NumberTheory
