/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import MathlibExt.Combinatorics.VonSzilySuperCatalan
import MathlibExt.NumberTheory.Recurrences.LucasAlternatingSquaredBinomialSum

/-!
# Shifted Catalan and alternating binomial convolutions with Lucas sequences

For any integer `p`, let `U = U(p, -1)` and `V = V(p, -1)` be the Lucas sequences satisfying
`X_{j+2} = p X_{j+1} + X_j` with `U_0 = 0`, `U_1 = 1`, `V_0 = 2`, `V_1 = p`.
Because the weights in both convolutions are invariant under reversing the summation index,
`sum_mul_lucasU_mul_lucasV_of_symm` reduces each sum to `U` times a scalar identity.

* For `lucasU_lucasV_sum_catalan_shifted`, the shifted Catalan convolution satisfies a boundary
  recurrence in the shift parameter `m` relating `n` at `m + 1` to `n + 2` at `m`, which closes
  by induction from the standard Catalan convolution at `m = 0`.
* For `lucasU_lucasV_sum_choose_four_n_even_alternating`, comparing the coefficient of `X^(4n)` in
  `(1 + X)^(4n) (X^2 - 1)^(2n) = (1 + X)^(6n) (X - 1)^(2n)` translates the alternating sum to an
  alternating sum of `C(2n, k) C(6n, 4n - k)`, which is evaluated by the `m = 3n` specialization
  of von Szily's super-Catalan identity.

## References

* John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
  Sequences*, The Fibonacci Quarterly 62 (2024), no. 1, 57–64, Propositions 2.5 and 2.7.
-/

namespace MetaMathlibExt

open Finset Polynomial

private theorem catalan_rec_Q (k : ℕ) :
    ((k : ℚ) + 2) * catalan (k + 1) = 2 * (2 * (k : ℚ) + 1) * catalan k := by
  have h1 : ((k + 2 : ℕ) : ℚ) * catalan (k + 1) = ((k + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 : ((k + 1 : ℕ) : ℚ) * (k + 1).centralBinom =
      2 * (2 * (k : ℚ) + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h3 : ((k + 1 : ℕ) : ℚ) * catalan k = (k.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  push_cast at h1 h2 h3
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk1
  linear_combination h2 + (k + 1 : ℚ) * h1 - 2 * (2 * (k : ℚ) + 1) * h3

private theorem sum_catalan_shifted (m n : ℕ) :
    ∑ k ∈ range (n + 1), (catalan (n - k + m) * catalan (k + m) : ℚ) =
      ((2 * m).choose m : ℚ) *
        (((n + m + 2) * (n + 1) : ℚ) / ((n + 2 * m + 1) * (n + 2 * m + 2))) *
        catalan (n + m + 1) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, one_mul]
    have hcat : ∑ k ∈ range (n + 1), (catalan (n - k) * catalan k : ℚ) = catalan (n + 1) := by
      have h := catalan_succ' n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y) n] at h
      have h' : ∑ k ∈ range (n + 1), catalan (n - k) * catalan k = catalan (n + 1) :=
        (sum_congr rfl fun k _ => mul_comm _ _).trans h.symm
      simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℚ) h'
    rw [hcat, mul_comm ((n : ℚ) + 2), div_self (mul_ne_zero (by positivity) (by positivity)),
      one_mul]
  | succ m ih =>
    have hsplit :
        ∑ j ∈ range (n + 2 + 1), (catalan (n + 2 - j + m) * catalan (j + m) : ℚ) =
          (∑ k ∈ range (n + 1), (catalan (n - k + (m + 1)) * catalan (k + (m + 1)) : ℚ)) +
            2 * (catalan m : ℚ) * catalan (n + m + 2) := by
      rw [sum_range_succ', sum_range_succ]
      have hmid :
          ∑ j ∈ range (n + 1), (catalan (n + 2 - (j + 1) + m) * catalan (j + 1 + m) : ℚ) =
            ∑ k ∈ range (n + 1), (catalan (n - k + (m + 1)) * catalan (k + (m + 1)) : ℚ) := by
        refine sum_congr rfl fun j hj => ?_
        have hjn := mem_range.mp hj
        rw [show n + 2 - (j + 1) + m = n - j + (m + 1) by omega,
          show j + 1 + m = j + (m + 1) by omega]
      rw [hmid, show n + 2 - (n + 1 + 1) + m = m by omega,
        show n + 1 + 1 + m = n + m + 2 by omega,
        show n + 2 - 0 + m = n + m + 2 by omega, Nat.zero_add]
      ring
    have hsum_eq :
        ∑ k ∈ range (n + 1), (catalan (n - k + (m + 1)) * catalan (k + (m + 1)) : ℚ) =
          (∑ j ∈ range (n + 2 + 1), (catalan (n + 2 - j + m) * catalan (j + m) : ℚ)) -
            2 * (catalan m : ℚ) * catalan (n + m + 2) := by
      linear_combination -hsplit
    have hc1 : (catalan (n + m + 3) : ℚ) =
        2 * (2 * ((n : ℚ) + m + 2) + 1) / ((n : ℚ) + m + 4) * catalan (n + m + 2) := by
      have hr := catalan_rec_Q (n + m + 2)
      rw [show n + m + 2 + 1 = n + m + 3 by omega] at hr
      push_cast at hr
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linear_combination hr
    have hc2 : (catalan m : ℚ) = ((2 * m).choose m : ℚ) / ((m : ℚ) + 1) := by
      have hm : ((m + 1 : ℕ) : ℚ) * catalan m = ((2 * m).choose m : ℚ) := by
        exact_mod_cast (succ_mul_catalan_eq_centralBinom m).trans
          (Nat.centralBinom_eq_two_mul_choose m)
      push_cast at hm
      rw [eq_div_iff (by positivity)]
      linear_combination hm
    have hc3 : ((2 * (m + 1)).choose (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
      have hm : ((m + 1 : ℕ) : ℚ) * (2 * (m + 1)).choose (m + 1) =
          2 * (2 * (m : ℚ) + 1) * (2 * m).choose m := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      push_cast at hm
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      linear_combination hm
    rw [hsum_eq, ih (n + 2), show n + 2 + m + 1 = n + m + 3 by omega,
      show n + (m + 1) + 1 = n + m + 2 by omega, hc1, hc2, hc3]
    push_cast
    field_simp
    ring

private theorem neg_one_pow_two_mul_sub {n k : ℕ} (hk : k ≤ 2 * n) :
    (-1 : ℤ) ^ (2 * n - k) = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two (2 * n - k), neg_one_pow_eq_pow_mod_two k,
    show (2 * n - k) % 2 = k % 2 by omega]

private theorem neg_one_pow_mul_natAbs_sub (n k : ℕ) :
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ ((k : ℤ) - n).natAbs = (-1 : ℤ) ^ k := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two k]
  have hmod : (n + ((k : ℤ) - n).natAbs) % 2 = k % 2 := by
    rcases le_or_gt n k with h | h
    · have ha : ((k : ℤ) - n).natAbs = k - n := by omega
      rw [ha]
      omega
    · have ha : ((k : ℤ) - n).natAbs = n - k := by omega
      rw [ha]
      omega
  rw [hmod]

private theorem sum_choose_four_n_eq_sum_six_n (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), ((2 * n).choose k * (4 * n).choose (2 * k) : ℤ) * (-1) ^ k =
      ∑ k ∈ range (2 * n + 1), (-1 : ℤ) ^ k * (2 * n).choose k * (6 * n).choose (4 * n - k) := by
  have hpoly :
      (1 + X : ℤ[X]) ^ (4 * n) * (X ^ 2 + C (-1)) ^ (2 * n) =
        (1 + X : ℤ[X]) ^ (6 * n) * (X + C (-1)) ^ (2 * n) := by
    have h1 : (X ^ 2 + C (-1) : ℤ[X]) ^ (2 * n) =
        (1 + X : ℤ[X]) ^ (2 * n) * (X + C (-1)) ^ (2 * n) := by
      rw [← mul_pow]
      congr 1
      rw [C_neg, C_1]
      ring
    rw [h1, ← mul_assoc, ← pow_add, show 4 * n + 2 * n = 6 * n by omega]
  have hlhs :
      ((1 + X : ℤ[X]) ^ (4 * n) * (X ^ 2 + C (-1)) ^ (2 * n)).coeff (4 * n) =
        ∑ k ∈ range (2 * n + 1),
          ((2 * n).choose k * (4 * n).choose (2 * k) : ℤ) * (-1) ^ k := by
    rw [add_pow (X ^ 2 : ℤ[X]) (C (-1)) (2 * n), mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ 2 * n := mem_range_succ_iff.mp hk
    have hterm :
        (1 + X : ℤ[X]) ^ (4 * n) *
            ((X ^ 2) ^ k * C (-1 : ℤ) ^ (2 * n - k) * ((2 * n).choose k : ℤ[X])) =
          C ((-1 : ℤ) ^ (2 * n - k) * ((2 * n).choose k : ℤ)) *
            ((1 + X : ℤ[X]) ^ (4 * n) * X ^ (2 * k)) := by
      rw [← C_eq_natCast, ← C_pow, ← pow_mul, map_mul]
      ring
    rw [hterm, coeff_C_mul, coeff_mul_X_pow', ite_eq_left (by omega : 2 * k ≤ 4 * n),
      coeff_one_add_X_pow, Nat.choose_symm (by omega : 2 * k ≤ 4 * n),
      neg_one_pow_two_mul_sub hkn]
    ring
  have hrhs :
      ((1 + X : ℤ[X]) ^ (6 * n) * (X + C (-1)) ^ (2 * n)).coeff (4 * n) =
        ∑ k ∈ range (2 * n + 1),
          (-1 : ℤ) ^ k * (2 * n).choose k * (6 * n).choose (4 * n - k) := by
    rw [add_pow (X : ℤ[X]) (C (-1)) (2 * n), mul_sum, finsetSum_coeff]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ 2 * n := mem_range_succ_iff.mp hk
    have hterm :
        (1 + X : ℤ[X]) ^ (6 * n) *
            (X ^ k * C (-1 : ℤ) ^ (2 * n - k) * ((2 * n).choose k : ℤ[X])) =
          C ((-1 : ℤ) ^ (2 * n - k) * ((2 * n).choose k : ℤ)) *
            ((1 + X : ℤ[X]) ^ (6 * n) * X ^ k) := by
      rw [← C_eq_natCast, ← C_pow, map_mul]
      ring
    rw [hterm, coeff_C_mul, coeff_mul_X_pow', ite_eq_left (by omega : k ≤ 4 * n),
      coeff_one_add_X_pow, neg_one_pow_two_mul_sub hkn]
  exact hlhs.symm.trans ((congrArg (fun p : ℤ[X] => p.coeff (4 * n)) hpoly).trans hrhs)

private theorem sum_choose_four_n_even_alternating (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), ((2 * n).choose k * (4 * n).choose (2 * k) : ℚ) * (-1) ^ k =
      (-1) ^ n * ((6 * n).choose (2 * n) * (2 * n).choose n : ℚ) / (3 * n).choose n := by
  have hle : (n : ℤ) ≤ ((3 * n : ℕ) : ℤ) := by exact_mod_cast (by omega : n ≤ 3 * n)
  have hlo : max (-((3 * n : ℕ) : ℤ)) (-(n : ℤ)) = -(n : ℤ) := max_eq_right (by omega)
  have hhi : min (((3 * n : ℕ) : ℤ)) ((n : ℤ)) = (n : ℤ) := min_eq_right hle
  have h3n : ((3 * n : ℕ) : ℤ) = 3 * (n : ℤ) := by push_cast; ring
  have hreindex :
      (∑ j ∈ Icc (-(n : ℤ)) n,
          (-1 : ℤ) ^ j.natAbs *
            ((2 * (3 * n)).choose (((3 * n : ℕ) : ℤ) + j).toNat : ℤ) *
            ((2 * n).choose ((n : ℤ) + j).toNat : ℤ)) =
        ∑ k ∈ range (2 * n + 1),
          (-1 : ℤ) ^ ((k : ℤ) - n).natAbs *
            ((6 * n).choose (2 * n + k) : ℤ) * ((2 * n).choose k : ℤ) := by
    symm
    refine sum_bij (fun k _ => (k : ℤ) - n) ?_ ?_ ?_ fun k _ => ?_
    · intro k hk
      have hk' := mem_range_succ_iff.mp hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k _ l _ he
      omega
    · intro j hj
      obtain ⟨hlo', hhi'⟩ := mem_Icc.mp hj
      have hnonneg : 0 ≤ j + (n : ℤ) := by omega
      have hc := Int.toNat_of_nonneg hnonneg
      exact ⟨(j + (n : ℤ)).toNat, mem_range_succ_iff.mpr (by omega), by omega⟩
    · have h1 : (((3 * n : ℕ) : ℤ) + ((k : ℤ) - n)).toNat = 2 * n + k := by
        rw [h3n]
        omega
      have h2 : ((n : ℤ) + ((k : ℤ) - n)).toNat = k := by omega
      rw [h1, h2, show 2 * (3 * n) = 6 * n by omega]
  have hsix :
      ((-1 : ℤ) ^ n *
          ∑ j ∈ Icc (-(n : ℤ)) n,
            (-1 : ℤ) ^ j.natAbs *
              ((2 * (3 * n)).choose (((3 * n : ℕ) : ℤ) + j).toNat : ℤ) *
              ((2 * n).choose ((n : ℤ) + j).toNat : ℤ)) =
        ∑ k ∈ range (2 * n + 1), (-1 : ℤ) ^ k * (2 * n).choose k * (6 * n).choose (4 * n - k) := by
    rw [hreindex, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn := mem_range_succ_iff.mp hk
    have hchoose : (6 * n).choose (2 * n + k) = (6 * n).choose (4 * n - k) := by
      rw [← Nat.choose_symm (show 2 * n + k ≤ 6 * n by omega),
        show 6 * n - (2 * n + k) = 4 * n - k by omega]
    rw [hchoose]
    calc
      (-1 : ℤ) ^ n * ((-1 : ℤ) ^ ((k : ℤ) - n).natAbs *
          ((6 * n).choose (4 * n - k) : ℤ) * ((2 * n).choose k : ℤ)) =
        ((-1 : ℤ) ^ n * (-1 : ℤ) ^ ((k : ℤ) - n).natAbs) *
          ((2 * n).choose k : ℤ) * ((6 * n).choose (4 * n - k) : ℤ) := by ring
      _ = (-1 : ℤ) ^ k * ((2 * n).choose k : ℤ) * ((6 * n).choose (4 * n - k) : ℤ) := by
        rw [neg_one_pow_mul_natAbs_sub]
  have hz :
      ∑ k ∈ range (2 * n + 1), ((2 * n).choose k * (4 * n).choose (2 * k) : ℤ) * (-1) ^ k =
        (-1 : ℤ) ^ n *
          ∑ j ∈ Icc (max (-((3 * n : ℕ) : ℤ)) (-(n : ℤ))) (min (((3 * n : ℕ) : ℤ)) (n : ℤ)),
            (-1 : ℤ) ^ j.natAbs *
              ((2 * (3 * n)).choose (((3 * n : ℕ) : ℤ) + j).toNat : ℤ) *
              ((2 * n).choose ((n : ℤ) + j).toNat : ℤ) := by
    rw [hlo, hhi, hsix]
    exact sum_choose_four_n_eq_sum_six_n n
  have hvs := MetaMathlibExt.von_szily_super_catalan_identity (3 * n) n
  rw [← hvs] at hz
  rw [show 3 * n + n = 4 * n by omega, show 2 * (3 * n) = 6 * n by omega] at hz
  have hdvd : (3 * n).factorial * n.factorial * (4 * n).factorial ∣
      (6 * n).factorial * (2 * n).factorial := by
    have h1 : (3 * n).factorial * n.factorial * (4 * n).factorial ≠ 0 := by positivity
    have h2 : (6 * n).factorial * (2 * n).factorial ≠ 0 := by positivity
    rw [← Nat.factorization_le_iff_dvd h1 h2]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.add_apply, Nat.factorization_def _ hp]
      have hlt : ∀ m, m ≤ 6 * n → Nat.log p m < 6 * n + 1 := fun m hm =>
        lt_of_le_of_lt (Nat.log_le_self p m) (by omega)
      have : Fact p.Prime := ⟨hp⟩
      rw [multiplicity_factorial (hlt (3 * n) (by omega)),
        multiplicity_factorial (hlt n (by omega)),
        multiplicity_factorial (hlt (4 * n) (by omega)),
        multiplicity_factorial (hlt (6 * n) (by omega)),
        multiplicity_factorial (hlt (2 * n) (by omega))]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hq_pos : 0 < p ^ k := pow_pos hp.pos k
      have hstep : ∀ a b q : ℕ, 0 < q → a / q + b / q + (a + b) / q ≤ 2 * a / q + 2 * b / q := by
        intro a b q hq
        have ha := Nat.div_add_mod a q
        have hb := Nat.div_add_mod b q
        have hma : a % q < q := Nat.mod_lt a hq
        have hmb : b % q < q := Nat.mod_lt b hq
        have h1 : (a + b) / q = a / q + b / q + (a % q + b % q) / q := by
          conv_lhs => rw [← ha, ← hb]
          rw [show q * (a / q) + a % q + (q * (b / q) + b % q) =
            (a % q + b % q) + q * (a / q + b / q) by ring, Nat.add_mul_div_left _ _ hq]
          omega
        have h2 : 2 * a / q = 2 * (a / q) + 2 * (a % q) / q := by
          conv_lhs => rw [← ha]
          rw [show 2 * (q * (a / q) + a % q) = 2 * (a % q) + q * (2 * (a / q)) by ring,
            Nat.add_mul_div_left _ _ hq]
          omega
        have h3 : 2 * b / q = 2 * (b / q) + 2 * (b % q) / q := by
          conv_lhs => rw [← hb]
          rw [show 2 * (q * (b / q) + b % q) = 2 * (b % q) + q * (2 * (b / q)) by ring,
            Nat.add_mul_div_left _ _ hq]
          omega
        have hrem : (a % q + b % q) / q ≤ 2 * (a % q) / q + 2 * (b % q) / q := by
          by_cases hab : a % q + b % q < q
          · rw [Nat.div_eq_of_lt hab]; exact Nat.zero_le _
          · have hle : (a % q + b % q) / q ≤ 1 := by
              rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
            have hge : 1 ≤ 2 * (a % q) / q + 2 * (b % q) / q := by
              by_cases hca : q ≤ 2 * (a % q)
              · exact le_add_of_le_left (Nat.div_pos hca hq)
              · exact le_add_of_le_right (Nat.div_pos (by omega) hq)
            exact hle.trans hge
        omega
      simpa only [show 3 * n + n = 4 * n by omega, show 2 * (3 * n) = 6 * n by omega] using
        hstep (3 * n) n (p ^ k) hq_pos
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hq := congrArg (Int.castRingHom ℚ) hz
  simp only [Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] at hq
  have hwz_val :
      (((6 * n).factorial * (2 * n).factorial /
          ((3 * n).factorial * n.factorial * (4 * n).factorial) : ℕ) : ℚ) =
        ((6 * n).factorial : ℚ) * (2 * n).factorial /
          ((3 * n).factorial * n.factorial * (4 * n).factorial) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [hq, hwz_val, Nat.cast_choose ℚ (show 2 * n ≤ 6 * n by omega),
    Nat.cast_choose ℚ (show n ≤ 2 * n by omega),
    Nat.cast_choose ℚ (show n ≤ 3 * n by omega),
    show 6 * n - 2 * n = 4 * n by omega, show 2 * n - n = n by omega,
    show 3 * n - n = 2 * n by omega]
  field_simp

@[expose] public section

set_option backward.proofsInPublic true in
/-- **Shifted Catalan convolution with Lucas sequences.** Let $p$ be an integer, let $U_n$ and
$V_n$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so $U_0 = 0$, $U_1 = 1$, $V_0 = 2$,
$V_1 = p$ and both satisfy $X_{j+2} = p X_{j+1} + X_j$, and let $C_j$ be the $j$-th Catalan
number. Then for all natural numbers $n$ and $m$ with $m \ge 1$, in the rationals,
$$\sum_{k=0}^{n} C_{n-k+m} C_{k+m} U_k V_{n-k} =
2 \binom{2m-1}{m} \frac{(n+m+2)(n+1)}{(n+2m+1)(n+2m+2)} C_{n+m+1} U_n.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023, Proposition 2.5. -/
public theorem lucasU_lucasV_sum_catalan_shifted (p : ℤ) (n m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Finset.range (n + 1),
        (catalan (n - k + m) * catalan (k + m) : ℚ) *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (n - k) =
      2 * ((2 * m - 1).choose m : ℚ) *
          (((n + m + 2) * (n + 1) : ℚ) / ((n + 2 * m + 1) * (n + 2 * m + 2))) *
        catalan (n + m + 1) * lucasU ⟨p, -1, by decide⟩ n := by
  let P : LucasSequenceParams := ⟨p, -1, by decide⟩
  let a (k : ℕ) : ℤ := (catalan (n - k + m) : ℤ) * catalan (k + m)
  have ha (k : ℕ) (hk : k ≤ n) : a (n - k) = a k := by
    simp only [a, Nat.sub_sub_self hk]
    exact mul_comm _ _
  have hweighted : ∑ k ∈ range (n + 1), a k * lucasU P k * lucasV P (n - k) =
      (∑ k ∈ range (n + 1), a k) * lucasU P n := by
    rw [← sum_range_reflect]
    refine (sum_congr rfl fun k hk => ?_).trans
      (sum_mul_lucasU_mul_lucasV_of_symm P n a ha)
    have hkn := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, ha k hkn]
  have hweightedQ := congrArg (Int.castRingHom ℚ) hweighted
  simp only [Int.coe_castRingHom, a, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hweightedQ
  have hbinom : 2 * ((2 * m - 1).choose m : ℚ) = ((2 * m).choose m : ℚ) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hnat : 2 * (2 * (r + 1) - 1).choose (r + 1) = (2 * (r + 1)).choose (r + 1) := by
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
        Nat.choose_succ_succ' (2 * r + 1) r, Nat.choose_symm_half r, two_mul]
    exact_mod_cast hnat
  change (∑ k ∈ range (n + 1),
    (catalan (n - k + m) * catalan (k + m) : ℚ) * lucasU P k * lucasV P (n - k)) =
    2 * ((2 * m - 1).choose m : ℚ) *
      (((n + m + 2) * (n + 1) : ℚ) / ((n + 2 * m + 1) * (n + 2 * m + 2))) *
      catalan (n + m + 1) * lucasU P n
  rw [hweightedQ, sum_catalan_shifted, ← hbinom]

set_option backward.proofsInPublic true in
/-- **Alternating sum of $\binom{2n}{k} \binom{4n}{2k}$ with Lucas sequences.** Let $p$ be an
integer and let $U_n$ and $V_n$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so $U_0 = 0$,
$U_1 = 1$, $V_0 = 2$, $V_1 = p$ and both satisfy $X_{j+2} = p X_{j+1} + X_j$. Then for every
natural number $n$, in the rationals,
$$\sum_{k=0}^{2n} (-1)^k \binom{2n}{k} \binom{4n}{2k} U_k V_{2n-k} =
(-1)^n \frac{\binom{6n}{2n} \binom{2n}{n}}{\binom{3n}{n}} U_{2n}.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023, Proposition 2.7. -/
public theorem lucasU_lucasV_sum_choose_four_n_even_alternating (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
        ((2 * n).choose k * (4 * n).choose (2 * k) : ℚ) * (-1) ^ k *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (2 * n - k) =
      (-1) ^ n * ((6 * n).choose (2 * n) * (2 * n).choose n : ℚ) / (3 * n).choose n *
        lucasU ⟨p, -1, by decide⟩ (2 * n) := by
  let P : LucasSequenceParams := ⟨p, -1, by decide⟩
  let a (k : ℕ) : ℤ := ((2 * n).choose k * (4 * n).choose (2 * k) : ℤ) * (-1) ^ k
  have ha (k : ℕ) (hk : k ≤ 2 * n) : a (2 * n - k) = a k := by
    simp only [a, Nat.choose_symm hk, show 2 * (2 * n - k) = 4 * n - 2 * k by omega,
      Nat.choose_symm (show 2 * k ≤ 4 * n by omega), neg_one_pow_two_mul_sub hk]
  have hweighted :
      ∑ k ∈ range (2 * n + 1), a k * lucasU P k * lucasV P (2 * n - k) =
        (∑ k ∈ range (2 * n + 1), a k) * lucasU P (2 * n) := by
    rw [← sum_range_reflect]
    refine (sum_congr rfl fun k hk => ?_).trans
      (sum_mul_lucasU_mul_lucasV_of_symm P (2 * n) a ha)
    have hkn := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, ha k hkn]
  have hweightedQ := congrArg (Int.castRingHom ℚ) hweighted
  simp only [Int.coe_castRingHom, a, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] at hweightedQ
  change (∑ k ∈ range (2 * n + 1),
    ((2 * n).choose k * (4 * n).choose (2 * k) : ℚ) * (-1) ^ k *
      lucasU P k * lucasV P (2 * n - k)) =
    (-1) ^ n * ((6 * n).choose (2 * n) * (2 * n).choose n : ℚ) / (3 * n).choose n *
      lucasU P (2 * n)
  rw [hweightedQ, sum_choose_four_n_even_alternating]

end

end MetaMathlibExt
