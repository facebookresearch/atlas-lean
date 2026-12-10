/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing rational denominators from a sum of two squares

## References

* K. Conrad, [*Sums of squares in $\mathbb Q$ and $F(T)$*](https://kconrad.math.uconn.edu/blurbs/linmultialg/sumsquareQF%28T%29.pdf),
  §2, Theorem 2.1, pp. 1–2.
-/

namespace MetaMathlibExt

open MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

private lemma cancel_square (n d : ℕ) (hd : 0 < d)
    (h : ∃ x y : ℕ, n * d ^ 2 = x ^ 2 + y ^ 2) : ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0,0,by decide⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₄
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hmem : p ∈ (n * d ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime,dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,
      Nat.mul_ne_zero hn.ne' (pow_ne_zero _ hd.ne')⟩
  have he := Nat.eq_sq_add_sq_iff.mp h p hmem h₄
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hprime,
    Nat.factorization_mul hn.ne' (pow_ne_zero _ hd.ne'), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at he
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hprime]
  exact Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)

/-- **Rational two-square descent for integers.** An integer $n$ is a sum of two rational
squares if and only if it is a sum of two integer squares.

Source: K. Conrad, [*Sums of squares in $\mathbb Q$ and $F(T)$*](https://kconrad.math.uconn.edu/blurbs/linmultialg/sumsquareQF%28T%29.pdf),
§2, Theorem 2.1, pp. 1–2; the converse follows from the inclusion of the integers
in the rationals. -/
public theorem int_sum_two_rat_squares_iff (n : ℤ) : IsSumTwoSquaresℚ (n : ℚ) ↔
    ∃ a b : ℤ, n = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨x,y,h⟩
    have hnon : 0 ≤ n := by
      exact_mod_cast (h.symm ▸ add_nonneg (sq_nonneg x) (sq_nonneg y) : 0 ≤ (n : ℚ))
    lift n to ℕ using hnon
    let d := x.den * y.den
    let a := x.num * (y.den : ℤ)
    let b := y.num * (x.den : ℤ)
    have hd : 0 < d := Nat.mul_pos x.den_pos y.den_pos
    have hx : x * (d : ℚ) = (a : ℚ) := by
      dsimp [d,a]; push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]
    have hy : y * (d : ℚ) = (b : ℚ) := by
      dsimp [d,b]; push_cast; rw [mul_comm (x.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
    have hq : (n : ℚ) * (d : ℚ) ^ 2 = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by
      rw [← hx,← hy]; push_cast at h; linear_combination (d : ℚ) ^ 2 * h
    have he : n * d ^ 2 = a.natAbs ^ 2 + b.natAbs ^ 2 := by
      exact_mod_cast (show (n : ℤ) * (d : ℤ) ^ 2 = (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 by
        simpa only [Int.natCast_natAbs,sq_abs] using (show (n : ℤ) * (d : ℤ) ^ 2 = a ^ 2 + b ^ 2 by
          exact_mod_cast hq))
    obtain ⟨u,v,h'⟩ := cancel_square n d hd ⟨a.natAbs,b.natAbs,he⟩
    exact ⟨u,v,by exact_mod_cast h'⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,by push_cast; rfl⟩

/-- **Rational square-class criterion for two squares.** A rational number in reduced form
$a/b$, $b>0$, is a sum of two rational squares if and only if the integer $ab$ is a sum of
two integer squares.

Source: K. Conrad, [*Sums of squares in $\mathbb Q$ and $F(T)$*](https://kconrad.math.uconn.edu/blurbs/linmultialg/sumsquareQF%28T%29.pdf),
§2, Theorem 2.1, pp. 1–2; this rational formulation is derived here by scaling by $b^2$. -/
public theorem rat_sum_two_squares_iff_num_mul_den (q : ℚ) : IsSumTwoSquaresℚ q ↔
    ∃ a b : ℤ, q.num * q.den = a ^ 2 + b ^ 2 := by
  rw [← int_sum_two_rat_squares_iff]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hs : ((q.num * q.den : ℤ) : ℚ) = q * (q.den : ℚ) ^ 2 := by
    push_cast; rw [← Rat.mul_den_eq_num q]; ring
  rw [hs]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x * q.den,y * q.den,by rw [h]; ring⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a / q.den,b / q.den,?_⟩
    field_simp; linear_combination h

end MetaMathlibExt
