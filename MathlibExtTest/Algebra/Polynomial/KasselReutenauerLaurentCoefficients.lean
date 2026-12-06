/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients

/-! # Tests for Kassel–Reutenauer Laurent coefficients and Chebyshev partial sums -/

open LaurentPolynomial Polynomial

namespace MetaMathlibExt

-- The boundary case is equality of the two constant polynomials, independently of the iff.
private theorem poly_one_eq_partialSum_zero :
    kasselReutenauerPoly 1 = chebyshevCPartialSum 0 := by
  ext k
  have h0 := kasselReutenauerCoeff_eq_one 1 0 (by decide) (by decide) (by decide)
  have hI : Finset.Icc 1 0 = ∅ := by decide
  simp only [coeff_kasselReutenauerPoly, coeff_chebyshevCPartialSum, Nat.reduceSub, h0, hI,
    Finset.sum_empty, add_zero, Nat.cast_one]

-- At the smallest positive index, the two negative monomials have exponent zero.
example : ((T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
    (kasselReutenauerPoly 1)).coeff.sum (fun _ c => |c|) = 4 := by
  rw [poly_one_eq_partialSum_zero, chebyshevCPartialSum_zero, map_one, mul_one]
  have hs : ((T 1 - 2 + T (-1)) : LaurentPolynomial ℤ).coeff.support ⊆ ({1, 0, -1} : Finset ℤ) := by
    intro i hi
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact Finsupp.mem_support_iff.mp hi (by
      simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_ofNat,
        Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2])
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)]
  norm_num [Finset.sum_insert, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_ofNat, Finsupp.single_apply]

-- The second partial sum contributes four in absolute value, but the third polynomial gives eight.
example : kasselReutenauerPoly 3 ≠ chebyshevCPartialSum 2 := by
  intro h
  have hcount := kasselReutenauer_C_abs_coeff_sum 3 (by decide)
  have hcard : ((Nat.divisors 3).filter Odd).card = 2 := by decide
  rw [h, hcard] at hcount
  have hinv : (T (-1) * T 1 : LaurentPolynomial ℤ) = 1 := by rw [← T_add]; simp
  have hfactor : (T (-1) * (T 1 - 1) ^ 2 : LaurentPolynomial ℤ) = T 1 - 2 + T (-1) := by
    linear_combination (T 1 - 2) * hinv
  rw [← hfactor, ← chebyshevCPartialSum_laurent_identity] at hcount
  have hs : ((T 3 + T (-3) - T 2 - T (-2)) : LaurentPolynomial ℤ).coeff.support ⊆
      ({3, -3, 2, -2} : Finset ℤ) := by
    intro i hi
    by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact Finsupp.mem_support_iff.mp hi (by
      simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Ne.symm hmem.1,
        Ne.symm hmem.2.1, Ne.symm hmem.2.2.1, Ne.symm hmem.2.2.2])
  norm_num at hcount
  change ((T 3 + T (-3) - T 2 - T (-2)) : LaurentPolynomial ℤ).coeff.sum
    (fun _ c => |c|) = 8 at hcount
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)] at hcount
  norm_num [Finset.sum_insert, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub] at hcount

-- Client: the nontrivial power `2 = 2^1` gives equality at the first partial sum.
example : kasselReutenauerPoly 2 = chebyshevCPartialSum 1 :=
  (kasselReutenauerPoly_eq_chebyshevCPartialSum_iff 2 (by decide)).2 ⟨1, by decide⟩

-- A power of two has only the trivial odd divisor despite its even divisors.
example : ((T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
    (kasselReutenauerPoly 8)).coeff.sum (fun _ c => |c|) = 4 := by
  rw [kasselReutenauer_C_abs_coeff_sum 8 (by decide)]
  decide

-- With several odd divisors, both signs of the Chebyshev endpoints occur.
example : ((T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
    (kasselReutenauerPoly 15)).coeff.sum (fun _ c => |c|) = 16 := by
  rw [kasselReutenauer_C_abs_coeff_sum 15 (by decide)]
  decide

-- At n = 1 the nonnegative endpoint is exactly zero and the negative filter is empty.
example :
    let r (d : ℕ) : ℤ := ((1 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)
    kasselReutenauerPoly 1 =
      (∑ d ∈ (Nat.divisors 1).filter (fun d => Odd d ∧ 0 ≤ r d),
        chebyshevCPartialSum (r d).toNat) -
      ∑ d ∈ (Nat.divisors 1).filter (fun d => Odd d ∧ r d < 0),
        chebyshevCPartialSum (-r d - 1).toNat := by
  dsimp only
  have hp : (Nat.divisors 1).filter (fun d => Odd d ∧
      0 ≤ ((1 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have hm : (Nat.divisors 1).filter (fun d => Odd d ∧
      ((1 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = ∅ := by decide
  rw [hp, hm, Finset.sum_singleton, Finset.sum_empty, sub_zero, poly_one_eq_partialSum_zero]
  congr 1

-- For n = 3 the divisors 1 and 3 have endpoints 2 and -1. Compute both filtered sums.
private theorem oddDivisorSum_three :
    let r (d : ℕ) : ℤ := ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)
    (∑ d ∈ (Nat.divisors 3).filter (fun d => Odd d ∧ 0 ≤ r d),
      chebyshevCPartialSum (r d).toNat) -
    (∑ d ∈ (Nat.divisors 3).filter (fun d => Odd d ∧ r d < 0),
      chebyshevCPartialSum (-r d - 1).toNat) = (X ^ 2 + X - 2 : ℤ[X]) := by
  dsimp only
  have hp : (Nat.divisors 3).filter (fun d => Odd d ∧
      0 ≤ ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have hm : (Nat.divisors 3).filter (fun d => Odd d ∧
      ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {3} := by decide
  rw [hp, hm, Finset.sum_singleton, Finset.sum_singleton]
  change chebyshevCPartialSum 2 - chebyshevCPartialSum 0 = _
  rw [chebyshevCPartialSum_one_two.2, chebyshevCPartialSum_zero]
  ring

-- Independently recover the coefficient of X from the original Chebyshev weights.
example : (kasselReutenauerPoly 3).coeff 1 = (X ^ 2 + X - 2 : ℤ[X]).coeff 1 := by
  have h1 := kasselReutenauerCoeff_eq_one 3 1 (by decide) (by decide) (by decide)
  have h2 := kasselReutenauerCoeff_eq_one 3 2 (by decide) (by decide) (by decide)
  have hI : Finset.Icc 1 (3 - 1 : ℕ) = {1, 2} := by decide
  rw [coeff_kasselReutenauerPoly, hI, Finset.sum_pair (by decide), h1, h2]
  norm_num [Chebyshev.C_one, Chebyshev.C_two, coeff_add, coeff_sub, coeff_X_pow, coeff_X,
    coeff_natCast_ite]

-- Client: the negative summand is F₀, not F₁, and it is subtracted.
example : kasselReutenauerPoly 3 = X ^ 2 + X - 2 :=
  (kasselReutenauerPoly_eq_oddDivisor_sum 3 (by decide)).trans oddDivisorSum_three

-- At three, the odd divisor three contributes two copies of exponent zero, but no other
-- exponent repeats. Both signs and the two odd-divisor summands matter here.
example : (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ)
    (kasselReutenauerPoly 3) = T 3 + T (-3) - T 2 - T (-2) + 2 - T 1 - T (-1) := by
  rw [(kasselReutenauer_C_div_pow_increasingSequences 3 (by decide)).2.2.1]
  have hd : (Nat.divisors 3).filter Odd = {1, 3} := by decide
  rw [hd, Finset.sum_pair (by decide)]
  norm_num [T_zero]
  ring

-- The length-two representation 1 + 2 = 3 has starting offset zero. No positive
-- progression of another length starting at that offset can represent the same integer.
example (h : ℕ) (hh : 1 ≤ h) (hs : ∑ j ∈ Finset.Icc (1 : ℤ) h, j = 3) : h = 2 := by
  apply ((kasselReutenauer_C_div_pow_increasingSequences 3 (by decide)).2.1
    h 2 0 0 hh (by decide) (by simpa using hs) (by decide) rfl).1

-- At weight three, the two interval differences are [-2,2] (d = 1) and {0} (d = 3).
private theorem signedIntervals_three :
    (∑ i ∈ Finset.Icc (-2 : ℤ) 3 \ Finset.Icc 3 3, T i) -
      (∑ i ∈ Finset.Icc (0 : ℤ) 2 \ Finset.Icc 1 2, T i) =
        (T (-2) + T (-1) + T 1 + T 2 : LaurentPolynomial ℤ) := by
  have hp : Finset.Icc (-2 : ℤ) 3 \ Finset.Icc 3 3 = {-2, -1, 0, 1, 2} := by decide
  have hn : Finset.Icc (0 : ℤ) 2 \ Finset.Icc 1 2 = {0} := by decide
  rw [hp, hn, Finset.sum_singleton]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

-- Compute the same Laurent polynomial independently via its ordinary polynomial form.
example : aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (kasselReutenauerPoly 3) =
    T (-2) + T (-1) + T 1 + T 2 := by
  rw [(kasselReutenauerPoly_eq_oddDivisor_sum 3 (by decide)).trans oddDivisorSum_three,
    map_sub, map_add, map_pow, aeval_X, map_ofNat]
  calc
    _ = (T 1 * T 1 + 2 * (T 1 * T (-1)) + T (-1) * T (-1) + (T 1 + T (-1)) - 2 :
        LaurentPolynomial ℤ) := by ring
    _ = _ := by
      simp only [← T_add]
      norm_num [T_zero]
      ring

-- Use the public Laurent formula at an index where both sign branches occur.
example : aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (kasselReutenauerPoly 3) =
    T (-2) + T (-1) + T 1 + T 2 := by
  rw [kasselReutenauerPoly_laurent_increasingSequences 3 (by decide)]
  have hp : (Nat.divisors 3).filter (fun d => Odd d ∧
      0 ≤ ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)) = {1} := by decide
  have hn : (Nat.divisors 3).filter (fun d => Odd d ∧
      ((3 / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ) < 0) = {3} := by decide
  rw [hp, hn, Finset.sum_singleton, Finset.sum_singleton]
  exact signedIntervals_three

end MetaMathlibExt
