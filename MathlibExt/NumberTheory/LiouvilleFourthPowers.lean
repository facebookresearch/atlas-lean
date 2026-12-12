/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Liouville's elementary fifty-three-biquadrate bound

For each of the six pairs among four variables, use the fourth powers of their sum and their
difference. The odd cross terms cancel. Lagrange's theorem first supplies the four variables
and then decomposes the quotient on division by six; the remainder needs at most five ones.

## References

* S. Kwon, [KAIST Problem of the Week 2009-6, solution](https://mathsci.kaist.ac.kr/pow/wp-content/uploads/2009/03/2009-6.pdf), p. 1.
* M. Waldschmidt, *Two Indo–French achievements*, 17 May 2013, slide 6 (Liouville's bound),
  <https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/CEFIPRA17052013VI.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Liouville's twelve-biquadrate identity.** For four elements of a commutative ring,
six times the square of the sum of their squares equals a sum of twelve fourth powers.
Each of the six unordered pairs contributes the fourth power of its sum and the fourth power
of its difference.

Source: S. Kwon, *Sum of integers of the fourth power*, KAIST Problem of the Week 2009-6,
p. 1, displayed expansion (the integer case),
<https://mathsci.kaist.ac.kr/pow/wp-content/uploads/2009/03/2009-6.pdf>. -/
public theorem liouville_biquadrate_identity {R : Type*} [CommRing R] (a b c d : R) :
    6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 =
      (a + b) ^ 4 + (a - b) ^ 4 + (a + c) ^ 4 + (a - c) ^ 4 + (a + d) ^ 4 + (a - d) ^ 4 +
      (b + c) ^ 4 + (b - c) ^ 4 + (b + d) ^ 4 + (b - d) ^ 4 + (c + d) ^ 4 + (c - d) ^ 4 := by ring

private def represented (s n : ℕ) : Prop := ∃ f : Fin s → ℕ, ∑ i, (f i) ^ 4 = n

private lemma plus {j k a b : ℕ} (h : represented j a) (h' : represented k b) :
    represented (j + k) (a + b) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'
  exact ⟨Fin.append f g, by rw [Fin.sum_univ_add]; simp⟩

private lemma twelve (n : ℕ) : represented 12 (6 * n ^ 2) := by
  obtain ⟨a, b, c, d, hh⟩ := Nat.sum_four_squares n
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  let D : ℤ := d
  let x : Fin 12 → ℤ :=
    ![A + B, A - B, A + C, A - C, A + D, A - D, B + C, B - C, B + D, B - D, C + D, C - D]
  refine ⟨fun i ↦ (x i).natAbs, ?_⟩
  have hab (z : ℤ) : ((z.natAbs : ℤ) ^ 4) = z ^ 4 := by
    rw [Int.natCast_natAbs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hab]
  have H : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (n : ℤ) := by dsimp [A, B, C, D]; exact_mod_cast hh
  rw [← H, liouville_biquadrate_identity]
  simp [x, Fin.sum_univ_succ]; ring

private lemma remainder5 (r : Fin 6) : represented 5 r.val := by
  refine ⟨fun i ↦ if i.val < r.val then 1 else 0, ?_⟩
  fin_cases r <;> decide +kernel

/-- **Liouville's Waring bound for fourth powers.** Every natural number is the sum of 53
nonnegative fourth powers; equivalently it is a sum of at most 53 positive fourth powers.

Source: S. Kwon, *Sum of integers of the fourth power*, KAIST Problem of the Week 2009-6,
p. 1, <https://mathsci.kaist.ac.kr/pow/wp-content/uploads/2009/03/2009-6.pdf>;
M. Waldschmidt, CEFIPRA seminar of 17 May 2013, slide 6, attributes the bound to Liouville
(1859), <https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/CEFIPRA17052013VI.pdf>. -/
public theorem sum_fifty_three_fourth_powers (n : ℕ) :
    ∃ f : Fin 53 → ℕ, ∑ i, (f i) ^ 4 = n := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (n / 6)
  have H := plus (plus (plus (twelve a) (twelve b)) (twelve c)) (twelve d)
  have hr := remainder5 ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  have hall := plus H hr
  change represented 53 (6 * a ^ 2 + 6 * b ^ 2 + 6 * c ^ 2 + 6 * d ^ 2 + n % 6) at hall
  rwa [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, h, Nat.div_add_mod] at hall

end MathlibExt.NumberTheory
