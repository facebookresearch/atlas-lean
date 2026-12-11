/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Divisibility in Pythagorean triples

Square residues modulo three, sixteen and five constrain the side products. For primitive
triples, the sum of two coprime squares also gives a square root of minus one modulo each
odd prime dividing the hypotenuse.

## References

* B. Heinold, *Notes for Number Theory*, chapter 5, p. 63, divisibility properties following
  the circle parametrization.
  <https://www.brianheinold.net/number_theory/Number_Theory_Notes_Heinold.pdf>
* E. Rowland, *Pythagorean Triples*, discussion of the prime factors of the hypotenuse.
  <https://ericrowland.github.io/investigations/pythagoreantriples.html>
-/

namespace PythagoreanTriple

/-- **Divisibility of side products.** For an integral Pythagorean triple $(a,b,c)$, both $3$
and $4$ divide $ab$, and both $5$ and $60$ divide $abc$.

Source: B. Heinold, *Notes for Number Theory*, chapter 5, p. 63, divisibility properties of
primitive triples, <https://www.brianheinold.net/number_theory/Number_Theory_Notes_Heinold.pdf>;
the product divisibilities for all integral triples are derived here. -/
public theorem side_product_divisibilities {a b c : ℤ} (h : PythagoreanTriple a b c) :
    3 ∣ a * b ∧ 4 ∣ a * b ∧ 5 ∣ a * b * c ∧ 60 ∣ a * b * c := by
  have reduce (k : ℕ) : (a : ZMod k) * a + (b : ZMod k) * b = (c : ZMod k) * c := by
    simpa only [Int.cast_add, Int.cast_mul] using congrArg (fun n : ℤ ↦ (n : ZMod k)) h.eq
  have h3 : ∀ x y z : ZMod 3, x * x + y * y = z * z → x * y = 0 := by decide
  have h5 : ∀ x y z : ZMod 5, x * x + y * y = z * z → x * y * z = 0 := by decide
  have h16 : ∀ x y z : ZMod 16, x * x + y * y = z * z → 4 * (x * y) = 0 := by decide +kernel
  have ha3 : (3 : ℤ) ∣ a * b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by
    push_cast; exact h3 _ _ _ (reduce _))
  have ha5 : (5 : ℤ) ∣ a * b * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by
    push_cast; exact h5 _ _ _ (reduce _))
  have hh : (16 : ℤ) ∣ 4 * (a * b) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mp (by
    push_cast; exact h16 _ _ _ (reduce _))
  have ha4 : (4 : ℤ) ∣ a * b := by omega
  have h12 := (show IsCoprime (3 : ℤ) 4 by decide).mul_dvd ha3 ha4
  exact ⟨ha3, ha4, ha5, (show IsCoprime (12 : ℤ) 5 by decide).mul_dvd (h12.mul_right c) ha5⟩

/-- **Prime divisors of a primitive hypotenuse.** If $a^2+b^2=c^2$, the legs $a,b$ are coprime
and $c>0$, then every prime divisor of $c$ is congruent to one modulo four.

Source: E. Rowland, *Pythagorean Triples*, discussion of prime factorization of the hypotenuse
in the section on the distribution of primitive triples,
<https://ericrowland.github.io/investigations/pythagoreantriples.html>. -/
public theorem hypotenuse_prime_mod_four {a b c : ℕ} (h : PythagoreanTriple a b c)
    (hab : a.Coprime b) (hc : 0 < c) {p : ℕ} (hp : p.Prime) (hd : p ∣ c) : p % 4 = 1 := by
  have he : c ^ 2 = a ^ 2 + b ^ 2 := by
    exact_mod_cast (show (c : ℤ) ^ 2 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 by
      simpa only [pow_two] using h.eq.symm)
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime he hab
  have hn := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hp, dvd_pow hd (by decide : 2 ≠ 0), by positivity⟩) hs
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hm : ∀ x y z : ZMod 4, x * x + y * y = z * z → 2 * z = 0 →
        2 * x = 0 ∧ 2 * y = 0 := by decide
    have hr := congrArg (fun n : ℤ ↦ (n : ZMod 4)) h.eq
    push_cast at hr
    obtain ⟨k, hk⟩ := hd
    have hz : (2 : ZMod 4) * (c : ZMod 4) = 0 := by
      rw [hk]; push_cast
      rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
    have hh := hm _ _ _ hr hz
    have even_of (n : ℕ) (he : 2 * (n : ZMod 4) = 0) : 2 ∣ n := by
      have hh := (ZMod.natCast_eq_zero_iff (2 * n) 4).mp (by push_cast; exact he); omega
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_of _ hh.1) (even_of _ hh.2) hab
  rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩; omega

end PythagoreanTriple
