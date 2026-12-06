/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SuperFibocatalanLucasAtomPowDvdLucasFactorial

/-!
# Divisibility and floor tests for Lucas atom powers

These tests derive a divisibility criterion for all powers from exact multiplicity,
check positive exponents at two atom indices, and exercise rational floor quotients
with positive, negative, and zero denominators.

Source: Kendra Killpatrick, "Super FiboCatalan Numbers and Their Lucas Analogues",
Journal of Integer Sequences 28 (2025), Article 25.5.8, Lemma 2
(quoted from Sagan and Tirrell, Lemma 3.1).
-/

namespace MathlibExtTest.NumberTheory.SuperFibocatalanLucasAtomPowDvdLucasFactorial

open MathlibExt.NumberTheory.SuperFibocatalanWanted

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d)
    (d n k : ℕ) (hd : 2 ≤ d) :
    P d ^ k ∣ lucasFactorial n ↔ k ≤ n / d := by
  obtain ⟨hdiv, hnot⟩ := (lucasAtom_pow_dvd_lucasFactorial P hP).1 d n hd
  constructor
  · intro h
    by_contra hle
    exact hnot ((pow_dvd_pow (P d) (by omega)).trans h)
  · intro hle
    exact (pow_dvd_pow (P d) hle).trans hdiv

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    P 2 ^ 3 ∣ lucasFactorial 7 ∧ ¬ P 2 ^ 4 ∣ lucasFactorial 7 := by
  simpa only [Nat.reduceDiv, Nat.reduceAdd] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).1 2 7 (by decide)

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    P 3 ^ 2 ∣ lucasFactorial 8 ∧ ¬ P 3 ^ 3 ∣ lucasFactorial 8 := by
  simpa only [Nat.reduceDiv, Nat.reduceAdd] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).1 3 8 (by decide)

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    ⌊(5 : ℚ) / 3⌋ + ⌊(8 : ℚ) / 3⌋ ≤ ⌊(13 : ℚ) / 3⌋ := by
  simpa only [Int.reduceAdd, Int.cast_ofNat] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).2 5 8 3

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    ⌊(5 : ℚ) / (-3)⌋ + ⌊(8 : ℚ) / (-3)⌋ ≤ ⌊(13 : ℚ) / (-3)⌋ := by
  simpa only [Int.reduceAdd, Int.cast_ofNat, Int.cast_neg] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).2 5 8 (-3)

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    ⌊(-5 : ℚ) / 3⌋ + ⌊(8 : ℚ) / 3⌋ ≤ ⌊(3 : ℚ) / 3⌋ := by
  simpa only [Int.reduceAdd, Int.cast_ofNat, Int.cast_neg] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).2 (-5) 8 3

example (P : ℕ → MvPolynomial (Fin 2) ℤ)
    (hP : ∀ n, 1 ≤ n → lucasPoly n = ∏ d ∈ n.divisors, P d) :
    ⌊(5 : ℚ) / 0⌋ + ⌊(8 : ℚ) / 0⌋ ≤ ⌊(13 : ℚ) / 0⌋ := by
  simpa only [Int.reduceAdd, Int.cast_ofNat, Int.cast_zero] using
    (lucasAtom_pow_dvd_lucasFactorial P hP).2 5 8 0

end MathlibExtTest.NumberTheory.SuperFibocatalanLucasAtomPowDvdLucasFactorial
