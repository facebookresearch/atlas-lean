/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime

/-!
# 2-generalized Markov triples as squares of Markov triples

Squaring the entries of a classical Markov triple gives a $2$-generalized Markov triple.
Conversely, for a $2$-generalized Markov triple $(A, B, C)$, the equation makes $ABC$
a square. Pairwise coprimality then forces each entry to be a square, and the positive
square roots form a classical Markov triple.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Proposition 4.17 and
  Proposition 2.3 (pairwise coprimality).
* Yasuaki Gyoda and Kodai Matsushita, *Generalization of Markov Diophantine Equation via
  Generalized Cluster Algebra*, The Electronic Journal of Combinatorics 30 (4) (2023),
  #P4.10, pp. 1–20, Theorem 11 and Corollary 8. The proof here uses pairwise coprimality
  instead of the tree enumeration in the published proof of Theorem 11.
-/

namespace MetaMathlibExt

/-- **2-generalized Markov triples are squares of Markov triples.** If $(a, b, c)$ is a Markov
triple, that is, a $0$-generalized Markov triple, then $(a^2, b^2, c^2)$ is a $2$-generalized
Markov triple. Conversely, for every $2$-generalized Markov triple $(A, B, C)$ there is a Markov
triple $(a, b, c)$ with $A = a^2$, $B = b^2$ and $C = c^2$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Proposition 4.17 (citing Gyoda and
Matsushita, published Theorem 11). -/
public theorem genMarkovTriple_two_iff_sq :
    (∀ a b c : ℕ, IsGenMarkovTriple 0 a b c → IsGenMarkovTriple 2 (a ^ 2) (b ^ 2) (c ^ 2)) ∧
      ∀ A B C : ℕ, IsGenMarkovTriple 2 A B C →
        ∃ a b c : ℕ, A = a ^ 2 ∧ B = b ^ 2 ∧ C = c ^ 2 ∧ IsGenMarkovTriple 0 a b c := by
  constructor
  · rintro a b c ⟨ha, hb, hc, he⟩
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    linear_combination congrArg (fun x : ℕ => x ^ 2) he
  · intro A B C h
    obtain ⟨hab, hbc, hac⟩ := h.pairwise_coprime
    obtain ⟨hA, hB, hC, he⟩ := h
    have hsum : (A + B + C) ^ 2 = 9 * (A * B * C) := by linear_combination he
    have hdvd : 3 ∣ A + B + C := (by decide : Nat.Prime 3).dvd_of_dvd_pow
      ⟨3 * (A * B * C), hsum.trans (mul_assoc 3 3 _)⟩
    obtain ⟨r, hr⟩ := hdvd
    have hprod : A * B * C = r ^ 2 := by
      apply mul_left_cancel₀ (by decide : (9 : ℕ) ≠ 0)
      rw [hr] at hsum
      linear_combination -hsum
    -- Each entry is coprime to the product of the other two.
    have habc : A.Coprime (B * C) := Nat.coprime_mul_iff_right.mpr ⟨hab, hac⟩
    have hbac : B.Coprime (A * C) := Nat.coprime_mul_iff_right.mpr ⟨hab.symm, hbc⟩
    have hcab : C.Coprime (A * B) := Nat.coprime_mul_iff_right.mpr ⟨hac.symm, hbc.symm⟩
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (a := A) (b := B * C) (c := r) (k := 2)
      (by rw [gcd_eq_nat_gcd, habc.gcd_eq_one]; exact isUnit_one)
      (by rw [← mul_assoc, hprod])
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (a := B) (b := A * C) (c := r) (k := 2)
      (by rw [gcd_eq_nat_gcd, hbac.gcd_eq_one]; exact isUnit_one)
      (by rw [← mul_assoc, mul_comm B A, hprod])
    obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (a := C) (b := A * B) (c := r) (k := 2)
      (by rw [gcd_eq_nat_gcd, hcab.gcd_eq_one]; exact isUnit_one)
      (by rw [mul_comm C, hprod])
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [ha] at hA
    rw [hb] at hB
    rw [hc] at hC
    rw [ha, hb, hc] at hsum
    simp only [Nat.pow_pos_iff, two_ne_zero, or_false] at hA hB hC
    refine ⟨hA, hB, hC, ?_⟩
    have hsq : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = (3 * a * b * c) ^ 2 := by
      linear_combination hsum
    simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using
      Nat.pow_left_injective (by decide) hsq

end MetaMathlibExt
