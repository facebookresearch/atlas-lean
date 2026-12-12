/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.NatCast
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic

/-!
# Normalized monomials in height-prime variables

Read one digit at a time. Only factorials of integers strictly below the characteristic
are inverted. A carry kills a product; without a carry its coefficient is given by Lucas.
-/

@[expose] public noncomputable section
namespace DividedPowerDigits
open Nat
variable (p : ℕ) [Fact p.Prime]
abbrev F := ZMod p
variable {A : Type*} [CommRing A] [Algebra (F p) A]

def digitTerm (z : A) (d : ℕ) := algebraMap (F p) A (d.factorial : F p)⁻¹ * z ^ d

lemma fac_ne {d : ℕ} (hd : d < p) : (d.factorial : F p) ≠ 0 :=
  ((IsUnit.natCast_factorial_iff_of_charP (A := F p) p).2 hd).ne_zero

lemma term_mul (z : A) {r s : ℕ} (h : r + s < p) :
    digitTerm p z r * digitTerm p z s =
      ((r + s).choose r : A) * digitTerm p z (r + s) := by
  have ar := fac_ne p (d := r) (by omega)
  have as' := fac_ne p (d := s) (by omega)
  have at' := fac_ne p h
  have hfac : (((r + s).choose r : ℕ) : F p) * r.factorial * s.factorial = (r + s).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (n := r + s) (k := r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast congrArg (Nat.cast : ℕ → F p) e
  have h' : (r.factorial : F p)⁻¹ * (s.factorial : F p)⁻¹ =
      (r + s).choose r * ((r + s).factorial : F p)⁻¹ := by
    field_simp; linear_combination -hfac
  have e := congrArg (algebraMap (F p) A) h'
  simp only [map_mul, map_natCast] at e
  simp only [digitTerm, pow_add]; linear_combination (z ^ r * z ^ s) * e

omit [Fact p.Prime] in
lemma term_carry {z : A} (hz : z ^ p = 0) {r s : ℕ} (h : p ≤ r + s) :
    digitTerm p z r * digitTerm p z s = 0 := by
  have v : z ^ (r + s) = 0 := pow_eq_zero_of_le h hz
  unfold digitTerm; rw [mul_mul_mul_comm, ← pow_add, v, mul_zero]

def word (z : ℕ → A) (k n : ℕ) : A :=
  if _h : n / p < n then digitTerm p (z k) (n % p) * word z (k + 1) (n / p) else 1
termination_by n

omit [Fact p.Prime] in
lemma word_zero (z : ℕ → A) (k : ℕ) : word p z k 0 = 1 := by rw [word]; simp

lemma word_step (z : ℕ → A) (k n : ℕ) :
    word p z k n = digitTerm p (z k) (n % p) * word p z (k + 1) (n / p) := by
  cases n with
  | zero => simp [word_zero, digitTerm]
  | succ n => rw [word, dite_eq_left (Nat.div_lt_self (by omega) (Fact.out : p.Prime).one_lt)]

private lemma lucas_low (n m : ℕ) : ((n.choose m : ℕ) : A) =
    (((n % p).choose (m % p) : ℕ) : A) * (((n / p).choose (m / p) : ℕ) : A) := by
  have e : (n.choose m : F p) = ((n % p).choose (m % p) * (n / p).choose (m / p) : ℕ) :=
    (ZMod.natCast_eq_natCast_iff ..).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
  simpa using congrArg (algebraMap (F p) A) e

/-- **Digit monomials multiply by the divided-power binomial coefficient.** Given a family
of elements whose $p$th powers vanish in a commutative algebra over the prime field, form
monomials from the digits of an index, dividing each digit power by its digit factorial.
For each starting position $k$, the product of the words for $n,m$ is $\binom{n+m}{n}$
times the word for $n+m$, using the same sequence starting at $k$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5 and Lemma 3C.6, printed pp. 286–287. The
normalized formula for families whose $p$th powers vanish is derived here. -/
theorem word_mul (z : ℕ → A) (hz : ∀ i, z i ^ p = 0) (k n m : ℕ) :
    word p z k n * word p z k m = ((n + m).choose n : A) * word p z k (n + m) := by
  by_cases hn : n = 0
  · subst n; simp [word_zero]
  by_cases hm : m = 0
  · subst m; simp [word_zero]
  have hp := (Fact.out : p.Prime).pos
  have rn := Nat.mod_lt n hp; have rm := Nat.mod_lt m hp
  rw [word_step p z k n, word_step p z k m, mul_mul_mul_comm]
  by_cases h : n % p + m % p < p
  · have low : (n + m) % p = n % p + m % p := Nat.add_mod_of_add_mod_lt h
    have high : (n + m) / p = n / p + m / p := Nat.add_div_eq_of_add_mod_lt h
    rw [term_mul p _ h, word_mul z hz (k + 1) (n / p) (m / p), word_step p z k (n + m),
      lucas_low p (n + m) n,
      low, high]; ring
  · have low : (n + m) % p < n % p := by
      rw [Nat.add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [term_carry p (hz k) (by omega), zero_mul, lucas_low p (n + m) n,
      Nat.choose_eq_zero_of_lt low, Nat.cast_zero, zero_mul, zero_mul]
termination_by n + m
decreasing_by
  have h₁ := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt
  have h₂ := Nat.div_le_self m p
  omega

end DividedPowerDigits
