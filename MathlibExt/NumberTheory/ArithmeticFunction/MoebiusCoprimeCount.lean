/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius inclusion–exclusion for coprime elements

For a nonzero modulus, the sum of the Möbius function over common divisors
is the coprimality indicator. Summing over a finite set counts the elements
coprime to the modulus by inclusion–exclusion.

The proofs are adapted from the Formal-Math repository's formalization of O. Baraskar and
I. Vukusic, “Bounds for Sets of Remainders,” Journal of Integer Sequences 29
(2026), Article 26.1.4.
-/

public section

namespace ArithmeticFunction

open scoped Moebius zeta

/-- For nonzero `P`, summing the Möbius function over divisors of `P` that
divide `q` gives the indicator of `P.Coprime q`. -/
theorem sum_ite_dvd_moebius_eq_ite_coprime {P q : ℕ} (hP : P ≠ 0) :
    (∑ d ∈ P.divisors, if d ∣ q then μ d else 0) =
      if P.Coprime q then (1 : ℤ) else 0 := by
  have hdivisors : (P.divisors.filter fun d ↦ d ∣ q) = (P.gcd q).divisors := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_left P q)]
    ext d
    simp +contextual [Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, hdivisors]
  simpa only [coe_mul_zeta_apply, ArithmeticFunction.one_apply, Nat.coprime_iff_gcd_eq_one] using
    congrArg (fun f : ArithmeticFunction ℤ ↦ f (P.gcd q)) moebius_mul_coe_zeta

/-- For nonzero `P`, the number of elements of `s` coprime to `P` is the
Möbius-weighted sum of the counts of multiples of each divisor of `P`. -/
theorem card_filter_coprime_eq_sum_moebius_multiples
    (s : Finset ℕ) {P : ℕ} (hP : P ≠ 0) :
    ((s.filter (P.Coprime)).card : ℤ) =
      ∑ d ∈ P.divisors, μ d * ((s.filter fun q ↦ d ∣ q).card : ℤ) := by
  calc
    ((s.filter (P.Coprime)).card : ℤ) = ∑ q ∈ s, if P.Coprime q then 1 else 0 := by simp
    _ = ∑ q ∈ s, ∑ d ∈ P.divisors, if d ∣ q then μ d else 0 := by
      exact Finset.sum_congr rfl fun q _ ↦ (sum_ite_dvd_moebius_eq_ite_coprime hP).symm
    _ = ∑ d ∈ P.divisors, ∑ q ∈ s, if d ∣ q then μ d else 0 := Finset.sum_comm
    _ = ∑ d ∈ P.divisors, μ d * ((s.filter fun q ↦ d ∣ q).card : ℤ) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter]
      simp [mul_comm]

end ArithmeticFunction
