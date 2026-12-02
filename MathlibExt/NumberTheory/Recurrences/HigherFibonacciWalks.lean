/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Rat.Defs
public import MathlibExt.NumberTheory.Recurrences.WeightedHigherFibSum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# Fibonacci walk counts

This file defines shifted Fibonacci self-convolutions.
`evenFibWalkCount_odd_length_eq_oddFibWalkCount` proves that the even and odd parts of the
ordinary Fibonacci self-convolution agree at odd length.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

/-- **The standard order-$m$ Fibonacci sequence.** A sequence $F : \mathbb{Z} \to \mathbb{Q}$ is
the standard order-$m$ Fibonacci sequence if it satisfies the $m$-step Fibonacci recurrence,
$F_i = 0$ for every natural number $i < m - 1$, and $F_{m-1} = 1$, where $m - 1$ is computed in
the integers. -/
def IsStandardHigherFib (m : ℕ) (F : ℤ → ℚ) : Prop :=
  IsHigherFibRecurrence m F ∧
    (∀ i : ℕ, i < m - 1 → F (i : ℤ) = 0) ∧
    F ((m : ℤ) - 1) = 1

/-- **First-moment weighted sum.** For a sequence $F : \mathbb{Z} \to \mathbb{Q}$, a natural number
$m$, integers $N$ and $l$, and a rational number $q$, $S_2(m,N,l,q) = \sum_{k=0}^{N} k q^k F_{k+l}$;
for $N < 0$ this is the empty sum $0$. The value does not depend on $m$. -/
def weightedHigherFibMomentSum (F : ℤ → ℚ) (_m : ℕ) (N l : ℤ)
    (q : ℚ) : ℚ :=
  if N < 0 then
    0
  else
    ∑ k ∈ Finset.range (N.toNat + 1),
      (k : ℚ) * q ^ (k : ℤ) * F ((k : ℤ) + l)

/-- **Shifted self-convolution.** For a sequence $F : \mathbb{Z} \to \mathbb{Q}$ and natural
numbers $m$ and $n$, the shifted self-convolution is
$w_n^{(m)} = \sum_{j=0}^{n} F_{j+m-1} F_{n-j+m-1}$, with the indices computed in the integers. -/
def higherFibWalk (F : ℤ → ℚ) (m n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    F ((j : ℤ) + (m : ℤ) - 1) * F ((n : ℤ) - (j : ℤ) + (m : ℤ) - 1)

/-- **Fibonacci numbers at integer indices.** For an integer $n$, $F_n$ is the $n$-th Fibonacci
number as a rational number: $F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_{n+1} + F_n$ for $n \ge 0$, and
$F_{-n} = (-1)^{n+1} F_n$ for $n > 0$. -/
abbrev fibQ (n : ℤ) : ℚ :=
  (Int.fib n : ℚ)

/-- **Fibonacci self-convolution.** For $n \ge 0$, $v_n$ is the rational number
$v_n = \sum_{j=0}^{n} F_{j+1} F_{n-j+1}$, where $F_i$ is the $i$-th Fibonacci number
($F_0 = 0$, $F_1 = 1$).

This sum encodes algebraically the number of Fibonacci tiling walks. -/
def fibWalkCount (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    fibQ ((j : ℤ) + 1) * fibQ ((n : ℤ) - (j : ℤ) + 1)

/-- **Even part of the Fibonacci self-convolution.** For $n \ge 0$, $E_n$ is the rational number
$\sum F_{j+1} F_{n-j+1}$, the sum taken over the even integers $j$ with $0 \le j \le n$, where
$F_i$ is the $i$-th Fibonacci number ($F_0 = 0$, $F_1 = 1$). -/
def evenFibWalkCount (n : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (n + 1)).filter Even,
    fibQ ((j : ℤ) + 1) * fibQ ((n : ℤ) - (j : ℤ) + 1)

/-- **Odd part of the Fibonacci walk count.** For a natural number $n$, this is the sum of
$F_{j+1} F_{n-j+1}$ over the odd $j$ with $0 \le j \le n$, where $F_k$ are the Fibonacci numbers
($F_0 = 0$, $F_1 = 1$, $F_{k+2} = F_{k+1} + F_k$). It is the part of
$v_n = \sum_{j=0}^{n} F_{j+1} F_{n-j+1}$ that comes from odd $j$. -/
def oddFibWalkCount (n : ℕ) : ℚ :=
  ∑ j ∈ (Finset.range (n + 1)).filter Odd,
    fibQ ((j : ℤ) + 1) * fibQ ((n : ℤ) - (j : ℤ) + 1)

/-- **Even and odd parts of the Fibonacci self-convolution agree at odd length.** Let $F_n$
denote the Fibonacci numbers ($F_0 = 0$, $F_1 = 1$) and, for $n \ge 0$, let $E_n$ and $O_n$ be
the sums of $F_{j+1} F_{n-j+1}$ over the even and over the odd integers $j$ with
$0 \le j \le n$. For every integer $k \ge 1$, $E_{2k-1} = O_{2k-1}$.

Source: Jan Sedlák and Antonín Slavík, "Walks in Tiled Rectangles
and Self-Convolutions of Higher-Order Fibonacci Numbers",
Lemma 5. -/
theorem evenFibWalkCount_odd_length_eq_oddFibWalkCount
    (k : ℕ) (hk : 1 ≤ k) :
    evenFibWalkCount (2 * k - 1) = oddFibWalkCount (2 * k - 1) := by
  let n := 2 * k - 1
  change evenFibWalkCount n = oddFibWalkCount n
  have hn : n % 2 = 1 := by
    dsimp [n]
    omega
  unfold evenFibWalkCount oddFibWalkCount
  -- Reflection across the interval swaps parity and interchanges the Fibonacci factors.
  refine Finset.sum_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.even_iff, Nat.odd_iff]
  all_goals intro j hj
  · omega
  · omega
  · exact Nat.sub_sub_self hj.1
  · exact Nat.sub_sub_self hj.1
  · rw [Nat.cast_sub hj.1, sub_sub_cancel]
    exact mul_comm _ _

end MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

end

namespace MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted

open PowerSeries

/-- **Recurrence for the shifted self-convolution of higher-order Fibonacci numbers.** Let
$m \ge 1$ and let $(F_n)_{n \in \mathbb{Z}}$ be a sequence of rational numbers with
$F_n = F_{n-1} + \dots + F_{n-m}$ for every integer $n$, $F_i = 0$ for $0 \le i < m - 1$ and
$F_{m-1} = 1$, and for $n \ge 0$ let $w_n = \sum_{j=0}^{n} F_{j+m-1} F_{n-j+m-1}$. Then for
every integer $n \ge 0$, $(m+1) w_{n+1} - 2m w_n = (n+m+2) F_{n+m} - (n+m) F_{n+m-1}$.

Source: Jan Sedlák and Antonín Slavík, "Walks in Tiled Rectangles
and Self-Convolutions of Higher-Order Fibonacci Numbers",
Theorem 1. -/
public theorem higherFibWalk_recurrence
    (m : ℕ) (hm : 1 ≤ m) (F : ℤ → ℚ)
    (hF : IsStandardHigherFib m F) (n : ℕ) :
    ((m : ℚ) + 1) * higherFibWalk F m (n + 1) -
        2 * (m : ℚ) * higherFibWalk F m n =
      ((n : ℚ) + (m : ℚ) + 2) * F ((n : ℤ) + (m : ℤ)) -
        ((n : ℚ) + (m : ℚ)) * F ((n : ℤ) + (m : ℤ) - 1) := by
  let a (j : ℕ) := F ((j : ℤ) + (m : ℤ) - 1)
  let A : ℚ⟦X⟧ := PowerSeries.mk a
  let D : ℚ⟦X⟧ := 1 - ∑ i ∈ Finset.range m, X ^ (i + 1)
  -- The initial zero window accounts for lags longer than the coefficient index.
  have hDA : D * A = 1 := by
    apply PowerSeries.ext
    intro j
    simp only [D, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_X_pow_mul']
    cases j with
    | zero => simp [A, a, hF.2.2]
    | succ j =>
      simp only [coeff_one, Nat.succ_ne_zero, ite_false, sub_eq_zero, A, coeff_mk, a]
      rw [hF.1]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i + 1 ≤ j.succ
      · rw [ite_eq_left h, Nat.cast_sub h]
        congr 1
        push_cast
        ring
      · rw [ite_eq_right h]
        have hi' := Finset.mem_range.mp hi
        let k := ((j.succ : ℤ) + (m : ℤ) - 1 - (i : ℤ) - 1).toNat
        have hk : (k : ℤ) = (j.succ : ℤ) + (m : ℤ) - 1 - (i : ℤ) - 1 := by
          dsimp [k]
          omega
        rw [← hk]
        exact hF.2.1 k (by omega)
  have hwalk (j : ℕ) : coeff j (A ^ 2) = higherFibWalk F m j := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => coeff i A * coeff k A)]
    change _ = ∑ i ∈ Finset.range (j + 1),
      F ((i : ℤ) + (m : ℤ) - 1) * F ((j : ℤ) - (i : ℤ) + (m : ℤ) - 1)
    simp only [A, coeff_mk, a]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  -- Multiply the denominator by 1 - X to telescope the finite geometric sum.
  have hsum (r : ℕ) :
      (1 - (X : ℚ⟦X⟧)) * (∑ i ∈ Finset.range r, X ^ (i + 1)) = X - X ^ (r + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ X (r + 1)]
      ring
  have hg : (1 - X) * D = 1 - C (2 : ℚ) * X + X ^ (m + 1) := by
    change (1 - X) * (1 - ∑ i ∈ Finset.range m, X ^ (i + 1)) = _
    rw [mul_sub, mul_one, hsum]
    simp only [map_ofNat]
    ring
  -- Differentiate D * A = 1, then clear the denominator using D * A = 1 again.
  have hp := congrArg (derivative (R := ℚ)) hDA
  simp only [Derivation.leibniz, smul_eq_mul, derivative_one] at hp
  have hA : derivative A = -(derivative D) * A ^ 2 := by
    calc
      derivative A = (D * A) * derivative A := by rw [hDA, one_mul]
      _ = (D * derivative A + A * derivative D) * A - derivative D * A ^ 2 := by ring
      _ = _ := by rw [hp]; ring
  have hg' := congrArg (derivative (R := ℚ)) hg
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, map_add, derivative_one, derivative_X,
    derivative_C, derivative_X_pow, mul_zero, add_zero, mul_one, zero_sub, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel] at hg'
  have hkey :
      (C ((m : ℚ) + 1) - C (m : ℚ) * X) * D - (1 - X) * X * derivative D =
        C ((m : ℚ) + 1) - C (2 * (m : ℚ)) * X := by
    simp only [map_add, map_one, map_mul] at hg' ⊢
    linear_combination (C (m : ℚ) + 1) * hg - X * hg'
  have hseries :
      (C ((m : ℚ) + 1) - C (2 * (m : ℚ)) * X) * A ^ 2 =
        C ((m : ℚ) + 1) * A - C (m : ℚ) * X * A + (1 - X) * X * derivative A := by
    rw [← hkey, hA]
    calc
      _ = (C ((m : ℚ) + 1) - C (m : ℚ) * X) * (D * A) * A +
          (1 - X) * X * (-(derivative D) * A ^ 2) := by ring
      _ = _ := by rw [hDA, mul_one]; ring
  have hshift (c : ℚ) (p : ℚ⟦X⟧) : coeff (n + 1) (C c * X * p) = c * coeff n p := by
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  have hmoment (j : ℕ) : coeff j (X * derivative A) = (j : ℚ) * coeff j A := by
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ j =>
      rw [coeff_succ_X_mul, coeff_derivative]
      simp only [Nat.cast_succ, mul_comm]
  have hc := congrArg (coeff (R := ℚ) (n + 1)) hseries
  rw [sub_mul, show (1 - X) * X * derivative A =
    X * derivative A - X * (X * derivative A) by ring] at hc
  simp only [map_sub (coeff (n + 1)), map_add (coeff (n + 1)), coeff_C_mul, hshift,
    coeff_succ_X_mul n (X * derivative A), hmoment, hwalk, A, coeff_mk, a,
    Nat.cast_add, Nat.cast_one] at hc
  rw [show (n : ℤ) + 1 + (m : ℤ) - 1 = (n : ℤ) + (m : ℤ) by ring] at hc
  linear_combination hc

end MathlibExt.NumberTheory.Recurrences.HigherFibonacciWalksWanted
