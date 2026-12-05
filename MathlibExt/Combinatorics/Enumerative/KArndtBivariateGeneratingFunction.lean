/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.BlockArndtGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.KArndtRecurrence
import all MathlibExt.Combinatorics.Enumerative.KArndtRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bivariate generating functions of generalized Arndt compositions

The empty composition and singletons account for the terms of length less than two. All other
compositions split into an admissible first pair and a shorter composition. Clearing the pair
series denominator gives the two cases of Checa and Ramírez, Theorem 11 (p. 15).
-/

namespace MetaMathlibExt

open PowerSeries

-- Reuse the first-pair decomposition and the univariate pair identity from the total-count proof.
open kArndtTotalCount_recurrence (pairCount count_pair count_of_lt pairSeries pair_mul)

namespace KArndtBivariateGeneratingFunction

noncomputable section

private abbrev countSeries (k : ℤ) := bivariateCountGF (kArndtCompositionCount k)

private abbrev liftSeries := PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ)

private abbrev mark (j : ℕ) : PowerSeries (Polynomial ℤ) := C (Polynomial.X ^ j)

private noncomputable def singletons : PowerSeries ℤ := mk fun n ↦ if n = 0 then 0 else 1

private lemma count_zero_parts (k : ℤ) (n : ℕ) :
    kArndtCompositionCount k n 0 = if n = 0 then 1 else 0 := by
  cases n <;> simp [kArndtCompositionCount]

private lemma count_one_part (k : ℤ) (n : ℕ) :
    kArndtCompositionCount k n 1 = if n = 0 then 0 else 1 := by
  cases n <;> simp [kArndtCompositionCount, Fin.forall_fin_one, Finset.filter_singleton]

private lemma coeff_count (k : ℤ) (n m : ℕ) :
    (coeff n (countSeries k)).coeff m = (kArndtCompositionCount k n m : ℤ) := by
  classical
  rw [coeff_bivariateCountGF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · simp [count_of_lt k (by omega : n < m)]

private lemma coeff_pair_product (k : ℤ) (n m : ℕ) :
    (coeff n (countSeries k * liftSeries (pairSeries k))).coeff m =
      (kArndtCompositionCount k n (m + 2) : ℤ) := by
  rw [mul_comm (countSeries k), count_pair, Nat.cast_sum]
  simp only [coeff_mul, Polynomial.finsetSum_coeff, liftSeries, coeff_map, pairSeries, coeff_mk,
    Polynomial.coeff_C_mul, coeff_count, Nat.cast_mul]

private lemma decompose (k : ℤ) :
    countSeries k = 1 + liftSeries singletons * mark 1 +
      countSeries k * liftSeries (pairSeries k) * mark 2 := by
  apply PowerSeries.ext
  intro n
  apply AddMonoidAlgebra.ext
  ext m
  rw [coeff_count]
  simp only [map_add, mark, coeff_mul_C, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
    coeff_pair_product, liftSeries, coeff_map, singletons, coeff_mk, Polynomial.coeff_C]
  rcases m with _ | _ | m
  · cases n <;> simp [count_zero_parts, coeff_one]
  · cases n <;> simp [count_one_part, coeff_one, Polynomial.coeff_one]
  · cases n <;> simp [coeff_one, Polynomial.coeff_one]

private lemma singletons_mul : singletons * (1 - X) = X := by
  ext n
  rcases n with _ | _ | n <;> simp [singletons, mul_sub, coeff_X, coeff_succ_mul_X]

private lemma clear_denominator (k : ℤ) (P : PowerSeries ℤ)
    (hP : pairSeries k * ((1 - X) * (1 - X ^ 2)) = P) :
    countSeries k * ((1 - X) * (1 - X ^ 2) - mark 2 * liftSeries P) =
      (1 - X ^ 2) * (1 - X + C Polynomial.X * X) := by
  have hpair := congrArg liftSeries hP
  have hshort := congrArg liftSeries singletons_mul
  simp only [liftSeries, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X] at hpair hshort
  have hd := decompose k
  simp only [mark, pow_one] at hd
  simp only [mark]
  linear_combination ((1 - X) * (1 - X ^ 2)) * hd +
    countSeries k * C (Polynomial.X ^ 2) * hpair +
    C Polynomial.X * (1 - X ^ 2) * hshort

end

end KArndtBivariateGeneratingFunction

open KArndtBivariateGeneratingFunction in
/-- **Generating function of $k$-Arndt compositions for $k \ge 0$.** Let $k \ge 0$ be an
integer, let $a_k(n, m)$ be the number of $k$-Arndt compositions of $n$ with $m$ parts, and let
$A_k(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} a_k(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$A_k(x, y)\,(1 - x - x^2 + x^3 - x^{3+k}y^2) = (1 - x^2)(1 - x(1 - y))$, that is,
$A_k(x, y) = (1 - x^2)(1 - x(1 - y))/(1 - x - x^2 + x^3 - x^{3+k}y^2)$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 11, case `k ≥ 0`
(`integers-2024-A35-thm-11`). -/
public theorem bivariateCountGF_kArndt_nonneg (k : ℕ) :
    bivariateCountGF (kArndtCompositionCount k) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (3 + k)) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have hp : pairSeries (k : ℤ) * ((1 - X) * (1 - X ^ 2)) = X ^ (3 + k) := by
    simpa [Nat.add_comm k 3] using pair_mul (k : ℤ)
  have h := clear_denominator (k : ℤ) _ hp
  rw [show liftSeries (X ^ (3 + k)) = X ^ (3 + k) by
    simp only [liftSeries, map_pow, PowerSeries.map_X]] at h
  linear_combination h

open KArndtBivariateGeneratingFunction in
/-- **Generating function of $k$-Arndt compositions for negative $k$.** Let $k' \ge 1$ and
$k = -k'$, let $a_k(n, m)$ be the number of $k$-Arndt compositions of $n$ with $m$ parts, and
let $A_k(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} a_k(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$A_k(x, y)\,(1 - x - x^2(1 + y^2) + x^3(1 - y^2) + y^2x^{2+k'}) = (1 - x^2)(1 - x(1 - y))$,
that is,
$A_k(x, y) = (1 - x^2)(1 - x(1 - y))/(1 - x - x^2(1 + y^2) + x^3(1 - y^2) + y^2x^{2-k})$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 11, case `k < 0`
(`integers-2024-A35-thm-11`). -/
public theorem bivariateCountGF_kArndt_neg (k' : ℕ) (hk' : 0 < k') :
    bivariateCountGF (kArndtCompositionCount (-(k' : ℤ))) *
        (1 - PowerSeries.X - PowerSeries.C (1 + Polynomial.X ^ 2) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - Polynomial.X ^ 2) * PowerSeries.X ^ 3 +
            PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (2 + k')) =
      (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have hp : pairSeries (-(k' : ℤ)) * ((1 - X) * (1 - X ^ 2)) =
      X ^ 2 + X ^ 3 - X ^ (2 + k') := by
    rw [pair_mul, ite_eq_right (by omega), neg_neg, Int.toNat_natCast, Nat.add_comm k' 2]
  have h := clear_denominator (-(k' : ℤ)) _ hp
  rw [show liftSeries (X ^ 2 + X ^ 3 - X ^ (2 + k')) =
      X ^ 2 + X ^ 3 - X ^ (2 + k') by
    simp only [liftSeries, map_pow, map_add, map_sub, PowerSeries.map_X]] at h
  simp only [map_add, map_sub, map_one]
  linear_combination h

end MetaMathlibExt
