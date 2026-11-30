/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LeonardoP
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LeonardoPFibonacciSum
import MathlibExt.NumberTheory.Recurrences.HonsbergerFibonacciP

set_option autoImplicit false

/-!
# Honsberger-type identity for generalized Leonardo `p`-numbers

This module proves the Honsberger-type identity `leonardoPK_honsberger` for the generalized
Leonardo `p`-numbers. It rewrites each Leonardo term as `(k + 1) * F_p(n + 1) - k` with
`leonardoPK_eq` and combines Honsberger's identity for the Fibonacci `p`-numbers `F_p` with two
identities for sums of `p` consecutive values of `F_p`. The Fibonacci identity is proved here
without the bounds `p ≤ m + 1` and `p ≤ n + 2` of `MetaMathlibExt.honsberger_fibonacciP`, by an
argument adapted from the private proof of that theorem in
`MathlibExt/NumberTheory/Recurrences/HonsbergerFibonacciP.lean`.

Source: "On Generalized Leonardo `p`-Numbers", Journal of Integer Sequences 27 (2024),
Article 24.4.6, Theorem 13
(<https://cs.uwaterloo.ca/journals/JIS/VOL27/Kuhapatanakul/kuha13.tex>).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LeonardoPWanted

open MetaMathlibExt

/-! The five lemmas below are adapted from the private proof of
`MetaMathlibExt.honsberger_fibonacciP` in
`MathlibExt/NumberTheory/Recurrences/HonsbergerFibonacciP.lean`. That theorem also assumes
`p ≤ m + 1` and `p ≤ n + 2`, which this module does not have, and its helpers are private there. -/

private theorem honsberger_uniform_recurrence
    (p : ℕ) (f : ℕ → ℕ)
    (hzero : f 0 = 0)
    (hone : ∀ r, 1 ≤ r → r ≤ p → f r = 1)
    (hrec : ∀ r, p < r → f r = f (r - 1) + f (r - p - 1))
    (r : ℕ) (hr : 1 ≤ r) :
    f (r + 1) = f r + f (r - p) := by
  by_cases hle : r + 1 ≤ p
  · have hrp : r ≤ p := by omega
    have hsub : r - p = 0 := by omega
    rw [hone (r + 1) (by omega) hle, hone r hr hrp, hsub, hzero]
  · have hgt : p < r + 1 := by omega
    rw [hrec (r + 1) hgt]
    have hpred : r + 1 - 1 = r := by omega
    have hsub : r + 1 - p - 1 = r - p := by omega
    rw [hpred, hsub]

private theorem honsberger_telescope
    (p n k : ℕ) (f : ℕ → ℕ)
    (hzero : f 0 = 0)
    (hone : ∀ r, 1 ≤ r → r ≤ p → f r = 1)
    (hrec : ∀ r, p < r → f r = f (r - 1) + f (r - p - 1)) :
    f (n + 2) + ∑ j ∈ Finset.range k, f (n + j + 2 - p) = f (n + k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    rw [← honsberger_uniform_recurrence p f hzero hone hrec (n + k + 2) (by omega)]
    congr 1

private theorem honsberger_base
    (p m n : ℕ) (f : ℕ → ℕ) (hp : 0 < p)
    (hzero : f 0 = 0)
    (hone : ∀ r, 1 ≤ r → r ≤ p → f r = 1)
    (hrec : ∀ r, p < r → f r = f (r - 1) + f (r - p - 1))
    (hm : m ≤ p) :
    f (m + 1) * f (n + 2) +
        ∑ j ∈ Finset.range p, f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) =
      f (m + n + 2) := by
  have hfm1 : f (m + 1) = 1 := by
    by_cases hmp : m < p
    · exact hone (m + 1) (by omega) (by omega)
    · have hmp_eq : m = p := by omega
      subst m
      rw [honsberger_uniform_recurrence p f hzero hone hrec p hp]
      rw [hone p hp le_rfl, Nat.sub_self, hzero]
  have hsubset : Finset.range m ⊆ Finset.range p := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hsum :
      (∑ j ∈ Finset.range p,
          f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p)) =
        ∑ j ∈ Finset.range m, f (n + j + 2 - p) := by
    calc
      (∑ j ∈ Finset.range p,
          f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p)) =
          ∑ j ∈ Finset.range m,
            f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) := by
            symm
            apply Finset.sum_subset hsubset
            intro j hjp hjm
            simp only [Finset.mem_range] at hjp hjm
            have hidx : m + 1 - (j + 1) = 0 := by omega
            rw [hidx, hzero, zero_mul]
      _ = ∑ j ∈ Finset.range m, f (n + j + 2 - p) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < m := Finset.mem_range.mp hj
        have hfirst : m + 1 - (j + 1) = m - j := by omega
        have hpos : 1 ≤ m - j := by omega
        have hle : m - j ≤ p := by omega
        have hsecond : n + (j + 1) + 1 - p = n + j + 2 - p := by omega
        rw [hfirst, hone (m - j) hpos hle, one_mul, hsecond]
  rw [hfm1, one_mul, hsum]
  rw [honsberger_telescope p n m f hzero hone hrec]
  congr 1
  omega

private theorem honsberger_induction_step
    (p m n : ℕ) (f : ℕ → ℕ)
    (hzero : f 0 = 0)
    (hone : ∀ r, 1 ≤ r → r ≤ p → f r = 1)
    (hrec : ∀ r, p < r → f r = f (r - 1) + f (r - p - 1))
    (hpm : p < m)
    (hprev :
      f ((m - 1) + 1) * f (n + 2) +
          ∑ j ∈ Finset.range p,
            f ((m - 1) + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) =
        f ((m - 1) + n + 2))
    (hback :
      f ((m - p - 1) + 1) * f (n + 2) +
          ∑ j ∈ Finset.range p,
            f ((m - p - 1) + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) =
        f ((m - p - 1) + n + 2)) :
    f (m + 1) * f (n + 2) +
        ∑ j ∈ Finset.range p,
          f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) =
      f (m + n + 2) := by
  have hfm := honsberger_uniform_recurrence p f hzero hone hrec m (by omega)
  have hsum :
      (∑ j ∈ Finset.range p,
          f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p)) =
        (∑ j ∈ Finset.range p,
          f ((m - 1) + 1 - (j + 1)) * f (n + (j + 1) + 1 - p)) +
        ∑ j ∈ Finset.range p,
          f ((m - p - 1) + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    have hr : 1 ≤ m - 1 - j := by omega
    have hleft : m + 1 - (j + 1) = (m - 1 - j) + 1 := by omega
    have hprev_index : (m - 1) + 1 - (j + 1) = m - 1 - j := by omega
    have hback_index : (m - p - 1) + 1 - (j + 1) = m - 1 - j - p := by omega
    rw [hleft, honsberger_uniform_recurrence p f hzero hone hrec (m - 1 - j) hr]
    rw [add_mul, hprev_index, hback_index]
  have hm_prev_index : m = (m - 1) + 1 := by omega
  have hm_back_index : m - p = (m - p - 1) + 1 := by omega
  have hfm_prev : f m = f ((m - 1) + 1) := congrArg f hm_prev_index
  have hfm_back : f (m - p) = f ((m - p - 1) + 1) := congrArg f hm_back_index
  have hprev' := hprev
  have hback' := hback
  have hprev_result : (m - 1) + n + 2 = m + n + 1 := by omega
  have hback_result : (m - p - 1) + n + 2 = m + n + 1 - p := by omega
  rw [hprev_result] at hprev'
  rw [hback_result] at hback'
  have hfinal :=
    honsberger_uniform_recurrence p f hzero hone hrec (m + n + 1) (by omega)
  have hfinal_index : m + n + 1 + 1 = m + n + 2 := by omega
  rw [hfinal_index] at hfinal
  rw [hfm, hsum, add_mul, hfm_prev, hfm_back]
  omega

private theorem honsberger_generic
    (p m n : ℕ) (f : ℕ → ℕ) (hp : 0 < p)
    (hzero : f 0 = 0)
    (hone : ∀ r, 1 ≤ r → r ≤ p → f r = 1)
    (hrec : ∀ r, p < r → f r = f (r - 1) + f (r - p - 1)) :
    f (m + 1) * f (n + 2) +
        ∑ j ∈ Finset.range p,
          f (m + 1 - (j + 1)) * f (n + (j + 1) + 1 - p) =
      f (m + n + 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ p
    · exact honsberger_base p m n f hp hzero hone hrec hm
    · exact honsberger_induction_step p m n f hzero hone hrec (by omega)
        (ih (m - 1) (by omega)) (ih (m - p - 1) (by omega))

private theorem sum_Icc_one_eq_range {M : Type*} [AddCommMonoid M] (p : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 p, g i = ∑ j ∈ Finset.range p, g (j + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

private def fibPZ (p : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then (fibonacciP p z.toNat : ℤ) else 0

private theorem fibPZ_of_sub (p a b : ℕ) :
    fibPZ p ((a : ℤ) - b) = (fibonacciP p (a - b) : ℤ) := by
  unfold fibPZ
  by_cases h : b ≤ a
  · have hnn : 0 ≤ (a : ℤ) - (b : ℤ) := by omega
    simp only [hnn, ↓reduceIte, Int.toNat_sub]
  · have hnn : ¬ 0 ≤ (a : ℤ) - (b : ℤ) := by omega
    have hab : a - b = 0 := by omega
    simp only [hnn, ↓reduceIte, hab, fibonacciP_zero, Nat.cast_zero]

private theorem leonardoZ_eq (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) (z : ℤ) :
    leonardoPKZ p k z = ((k : ℤ) + 1) * fibPZ p (z + 1) - k := by
  unfold leonardoPKZ fibPZ
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte]
    have hz1 : 0 ≤ z + 1 := by omega
    simp only [hz1, ↓reduceIte]
    have hto : (z + 1).toNat = z.toNat + 1 := by omega
    rw [hto]
    exact leonardoPK_eq p k z.toNat hp hk
  · simp only [hz, ↓reduceIte]
    by_cases hz1 : 0 ≤ z + 1
    · simp only [hz1, ↓reduceIte]
      have hto : (z + 1).toNat = 0 := by omega
      rw [hto, fibonacciP_zero, Nat.cast_zero, mul_zero, zero_sub]
    · simp only [hz1, ↓reduceIte, mul_zero, zero_sub]

private theorem honsberger_fib (p m n : ℕ) (hp : 1 ≤ p) :
    fibonacciP p (m + 1) * fibonacciP p (n + 2) +
        ∑ j ∈ Finset.range p,
          fibonacciP p (m + 1 - (j + 1)) *
            fibonacciP p (n + (j + 1) + 1 - p) =
      fibonacciP p (m + n + 2) :=
  honsberger_generic p m n (fibonacciP p) (by omega) (fibonacciP_zero p)
    (fibonacciP_eq_one p) (fibonacciP_rec p)

private theorem sum_right_aux (p n : ℕ) :
    fibonacciP p (n + p + 2) =
      fibonacciP p (n + 2) +
        ∑ i ∈ Finset.Icc 1 p, fibonacciP p (n + i + 1 - p) := by
  have htel := honsberger_telescope p n p (fibonacciP p) (fibonacciP_zero p)
    (fibonacciP_eq_one p) (fibonacciP_rec p)
  have hrew : (∑ j ∈ Finset.range p, fibonacciP p (n + j + 2 - p)) =
      ∑ i ∈ Finset.Icc 1 p, fibonacciP p (n + i + 1 - p) := by
    rw [sum_Icc_one_eq_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hj2 : n + j + 2 = n + (j + 1) + 1 := by omega
    rw [hj2]
  rw [hrew] at htel
  omega

private theorem fib_small (p : ℕ) (hp : 1 ≤ p) :
    ∀ m, m ≤ p → fibonacciP p (m + p + 1) = m + 1 := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hrec := honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
      (fibonacciP_eq_one p) (fibonacciP_rec p) p hp
    rw [fibonacciP_eq_one p p hp le_rfl, Nat.sub_self, fibonacciP_zero] at hrec
    have heq : 0 + p + 1 = p + 1 := by omega
    rw [heq, hrec]
  | succ m ih =>
    intro hm
    have hm' : m ≤ p := by omega
    have ih' := ih hm'
    have hrec := honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
      (fibonacciP_eq_one p) (fibonacciP_rec p) (m + p + 1) (by omega)
    have hsub : m + p + 1 - p = m + 1 := by omega
    rw [hsub, fibonacciP_eq_one p (m + 1) (by omega) (by omega), ih'] at hrec
    have heq : m + 1 + p + 1 = (m + p + 1) + 1 := by omega
    rw [heq, hrec]

private theorem fib_succ_one (p m : ℕ) (hp : 1 ≤ p) (hm : m ≤ p) :
    fibonacciP p (m + 1) = 1 := by
  by_cases hlt : m < p
  · exact fibonacciP_eq_one p (m + 1) (by omega) (by omega)
  · have heq : m = p := by omega
    rw [heq]
    have hrec := honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
      (fibonacciP_eq_one p) (fibonacciP_rec p) p hp
    rw [fibonacciP_eq_one p p hp le_rfl, Nat.sub_self, fibonacciP_zero] at hrec
    exact hrec

private theorem sum_range_if_one (m p : ℕ) (hmp : m ≤ p) :
    ∑ j ∈ Finset.range p, (if j < m then 1 else 0) = m := by
  induction p, hmp using Nat.le_induction with
  | base =>
    have hcongr : ∀ j ∈ Finset.range m, (if j < m then (1 : ℕ) else 0) = 1 := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [hj]
    rw [Finset.sum_congr rfl hcongr]
    simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ]
    have hif : (if n < m then (1 : ℕ) else 0) = 0 := by
      have hnm : ¬ n < m := by omega
      simp [hnm]
    rw [hif, add_zero]
    exact ih

private theorem sum_small (p m : ℕ) (hm : m ≤ p) :
    ∑ i ∈ Finset.Icc 1 p, fibonacciP p (m + 1 - i) = m := by
  rw [sum_Icc_one_eq_range]
  have hcongr : ∀ j ∈ Finset.range p,
      fibonacciP p (m + 1 - (j + 1)) = (if j < m then 1 else 0) := by
    intro j hj
    by_cases hjm : j < m
    · have hidx : m + 1 - (j + 1) = m - j := by omega
      have hpos : 1 ≤ m - j := by omega
      have hle : m - j ≤ p := by omega
      rw [hidx, fibonacciP_eq_one p (m - j) hpos hle]
      simp [hjm]
    · have hidx : m + 1 - (j + 1) = 0 := by omega
      rw [hidx, fibonacciP_zero]
      simp [hjm]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_range_if_one m p hm

private theorem sum_left_aux (p : ℕ) (hp : 1 ≤ p) (m : ℕ) :
    fibonacciP p (m + p + 1) =
      fibonacciP p (m + 1) + ∑ i ∈ Finset.Icc 1 p, fibonacciP p (m + 1 - i) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ p
    · have hL := fib_small p hp m hm
      have hF1 := fib_succ_one p m hp hm
      have hS := sum_small p m hm
      omega
    · have hlt : p < m := by omega
      have hm1_lt : m - 1 < m := by omega
      have hmp_lt : m - p - 1 < m := by omega
      have ih1 := ih (m - 1) hm1_lt
      have ih2 := ih (m - p - 1) hmp_lt
      have e1 : (m - 1) + p + 1 = m + p := by omega
      have e2 : (m - 1) + 1 = m := by omega
      have e4 : (m - p - 1) + p + 1 = m := by omega
      have e5 : (m - p - 1) + 1 = m - p := by omega
      rw [e1, e2] at ih1
      rw [e4, e5] at ih2
      have hL := honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
        (fibonacciP_eq_one p) (fibonacciP_rec p) (m + p) (by omega)
      have hLsub : m + p - p = m := by omega
      rw [hLsub] at hL
      have hR := honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
        (fibonacciP_eq_one p) (fibonacciP_rec p) m (by omega)
      have hS : (∑ i ∈ Finset.Icc 1 p, fibonacciP p (m + 1 - i)) =
          (∑ i ∈ Finset.Icc 1 p, fibonacciP p (m - i)) +
            ∑ i ∈ Finset.Icc 1 p, fibonacciP p (m - p - i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_Icc] at hi
        have hi_le : i ≤ p := hi.2
        have hmi : 1 ≤ m - i := by omega
        have hidx : m + 1 - i = (m - i) + 1 := by omega
        have hsub : m - i - p = m - p - i := by omega
        rw [hidx, honsberger_uniform_recurrence p (fibonacciP p) (fibonacciP_zero p)
          (fibonacciP_eq_one p) (fibonacciP_rec p) (m - i) hmi, hsub]
      have heq : m + p + 1 = (m + p) + 1 := by omega
      rw [heq, hL, hR, hS]
      omega

private theorem honsberger_nat_Icc (p m n : ℕ) (hp : 1 ≤ p) :
    fibonacciP p (m + 1) * fibonacciP p (n + 2) +
        ∑ i ∈ Finset.Icc 1 p, fibonacciP p (m + 1 - i) *
          fibonacciP p (n + i + 1 - p) =
      fibonacciP p (m + n + 2) := by
  have h := honsberger_fib p m n hp
  have hrew : (∑ j ∈ Finset.range p, fibonacciP p (m + 1 - (j + 1)) *
      fibonacciP p (n + (j + 1) + 1 - p)) =
      ∑ i ∈ Finset.Icc 1 p, fibonacciP p (m + 1 - i) *
        fibonacciP p (n + i + 1 - p) := by
    rw [sum_Icc_one_eq_range]
  rw [hrew] at h
  exact h

private theorem honsberger_int (p m n : ℕ) (hp : 1 ≤ p) :
    (fibonacciP p (m + 1) : ℤ) * (fibonacciP p (n + 2) : ℤ) +
        ∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ) *
          (fibonacciP p (n + i + 1 - p) : ℤ) =
      (fibonacciP p (m + n + 2) : ℤ) := by
  have h := honsberger_nat_Icc p m n hp
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) h

private theorem sum_left_int (p m : ℕ) (hp : 1 ≤ p) :
    (fibonacciP p (m + p + 1) : ℤ) =
      (fibonacciP p (m + 1) : ℤ) +
        ∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ) := by
  have h := sum_left_aux p hp m
  simpa only [Nat.cast_add, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) h

private theorem sum_right_int (p n : ℕ) :
    (fibonacciP p (n + p + 2) : ℤ) =
      (fibonacciP p (n + 2) : ℤ) +
        ∑ i ∈ Finset.Icc 1 p, (fibonacciP p (n + i + 1 - p) : ℤ) := by
  have h := sum_right_aux p n
  simpa only [Nat.cast_add, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℤ) h

private theorem leonardoZ_left (p k m i : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    leonardoPKZ p k ((m : ℤ) - i) =
      ((k : ℤ) + 1) * (fibonacciP p (m + 1 - i) : ℤ) - k := by
  have hZ := leonardoZ_eq p k hp hk ((m : ℤ) - i)
  have heq : (m : ℤ) - (i : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) - (i : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [heq, fibPZ_of_sub] at hZ
  exact hZ

private theorem leonardoZ_right (p k n i : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    leonardoPKZ p k ((n : ℤ) - p + i) =
      ((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k := by
  have hZ := leonardoZ_eq p k hp hk ((n : ℤ) - p + i)
  have heq : (n : ℤ) - (p : ℤ) + (i : ℤ) + 1 = ((n + i + 1 : ℕ) : ℤ) - (p : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [heq, fibPZ_of_sub] at hZ
  exact hZ

-- The statement retains the source's hypotheses `1 ≤ m` and `1 ≤ n`, which the proof does not use.
set_option linter.unusedVariables false in
/-- **Honsberger-type identity for generalized Leonardo $p$-numbers.** Let $p$, $k$, $m$ and $n$
be natural numbers with $p, k, m, n \ge 1$. Write $\mathcal{L}$ for the generalized Leonardo
$p$-numbers $\mathcal{L}_{p,k}$, extended to negative integers by $\mathcal{L}(t) = -k$ for
$t < 0$. Then
$$
\mathcal{L}(m)\mathcal{L}(n+1) + \sum_{i=1}^{p} \mathcal{L}(m-i)\mathcal{L}(n-p+i) =
(k+1)\mathcal{L}(m+n+1) - k\bigl(\mathcal{L}(m+p) + \mathcal{L}(n+p+1)\bigr) + pk^2 + k.
$$

The arguments that occur are at least $-p$, and on $[-p, -1]$ the value $-k$ is the one forced by
the recurrence $\mathcal{L}(t) = \mathcal{L}(t-1) + \mathcal{L}(t-p-1) + k$ read backwards. The
paper prints the summation index as $j$ in $\mathcal{L}(m-j)$; it is corrected to $i$ here.

Source: "On Generalized Leonardo `p`-Numbers", Journal
of Integer Sequences 27 (2024), Article 24.4.6,
Theorem 13. -/
public theorem leonardoPK_honsberger (p k m n : ℕ)
    (hp : 1 ≤ p) (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    leonardoPK p k m * leonardoPK p k (n + 1) +
        ∑ i ∈ Finset.Icc 1 p, leonardoPKZ p k ((m : ℤ) - i) *
          leonardoPKZ p k ((n : ℤ) - p + i) =
      ((k : ℤ) + 1) * leonardoPK p k (m + n + 1) -
        (k : ℤ) * (leonardoPK p k (m + p) +
          leonardoPK p k (n + p + 1)) +
        (p : ℤ) * k ^ 2 + (k : ℤ) := by
  have hH := honsberger_int p m n hp
  have hS1 := sum_left_int p m hp
  have hS2 := sum_right_int p n
  have hLm := leonardoPK_eq p k m hp hk
  have hLn1 : leonardoPK p k (n + 1) =
      ((k : ℤ) + 1) * (fibonacciP p (n + 2) : ℤ) - k := by
    have h := leonardoPK_eq p k (n + 1) hp hk
    have e : n + 1 + 1 = n + 2 := by omega
    rw [e] at h
    exact h
  have hLmn : leonardoPK p k (m + n + 1) =
      ((k : ℤ) + 1) * (fibonacciP p (m + n + 2) : ℤ) - k := by
    have h := leonardoPK_eq p k (m + n + 1) hp hk
    have e : m + n + 1 + 1 = m + n + 2 := by omega
    rw [e] at h
    exact h
  have hLmp := leonardoPK_eq p k (m + p) hp hk
  have hLnp : leonardoPK p k (n + p + 1) =
      ((k : ℤ) + 1) * (fibonacciP p (n + p + 2) : ℤ) - k := by
    have h := leonardoPK_eq p k (n + p + 1) hp hk
    have e : n + p + 1 + 1 = n + p + 2 := by omega
    rw [e] at h
    exact h
  have hsum_rw : (∑ i ∈ Finset.Icc 1 p, leonardoPKZ p k ((m : ℤ) - i) *
      leonardoPKZ p k ((n : ℤ) - p + i)) =
      ∑ i ∈ Finset.Icc 1 p, (((k : ℤ) + 1) * (fibonacciP p (m + 1 - i) : ℤ) - k) *
        (((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k) := by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [leonardoZ_left p k m i hp hk, leonardoZ_right p k n i hp hk]
  rw [hLm, hLn1, hLmn, hLmp, hLnp, hsum_rw]
  have hexpand : (∑ i ∈ Finset.Icc 1 p, (((k : ℤ) + 1) *
      (fibonacciP p (m + 1 - i) : ℤ) - k) *
        (((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k)) =
      ((k : ℤ) + 1) ^ 2 *
        (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ) *
          (fibonacciP p (n + i + 1 - p) : ℤ)) -
        ((k : ℤ) + 1) * k * (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ)) -
        ((k : ℤ) + 1) * k * (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (n + i + 1 - p) : ℤ)) +
        (p : ℤ) * k ^ 2 := by
    have hterm : ∀ i ∈ Finset.Icc 1 p,
        (((k : ℤ) + 1) * (fibonacciP p (m + 1 - i) : ℤ) - k) *
          (((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k) =
          ((k : ℤ) + 1) ^ 2 *
            ((fibonacciP p (m + 1 - i) : ℤ) * (fibonacciP p (n + i + 1 - p) : ℤ)) -
            ((k : ℤ) + 1) * k * (fibonacciP p (m + 1 - i) : ℤ) -
            ((k : ℤ) + 1) * k * (fibonacciP p (n + i + 1 - p) : ℤ) + k ^ 2 := by
      intro i _hi
      ring
    calc (∑ i ∈ Finset.Icc 1 p, (((k : ℤ) + 1) *
          (fibonacciP p (m + 1 - i) : ℤ) - k) *
            (((k : ℤ) + 1) * (fibonacciP p (n + i + 1 - p) : ℤ) - k))
          = ∑ i ∈ Finset.Icc 1 p, (((k : ℤ) + 1) ^ 2 *
              ((fibonacciP p (m + 1 - i) : ℤ) * (fibonacciP p (n + i + 1 - p) : ℤ)) -
              ((k : ℤ) + 1) * k * (fibonacciP p (m + 1 - i) : ℤ) -
              ((k : ℤ) + 1) * k * (fibonacciP p (n + i + 1 - p) : ℤ) + k ^ 2) :=
            Finset.sum_congr rfl hterm
        _ = ((k : ℤ) + 1) ^ 2 *
            (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ) *
              (fibonacciP p (n + i + 1 - p) : ℤ)) -
            ((k : ℤ) + 1) * k * (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (m + 1 - i) : ℤ)) -
            ((k : ℤ) + 1) * k * (∑ i ∈ Finset.Icc 1 p, (fibonacciP p (n + i + 1 - p) : ℤ)) +
            (p : ℤ) * k ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hexpand]
  linear_combination ((k : ℤ) + 1) ^ 2 * hH + ((k : ℤ) + 1) * k * hS1 +
    ((k : ℤ) + 1) * k * hS2

end MathlibExt.NumberTheory.LeonardoPWanted
