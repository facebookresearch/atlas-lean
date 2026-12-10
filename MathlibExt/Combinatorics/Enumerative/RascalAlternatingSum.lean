/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RascalBinomialSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Alternating sums of even generalized Rascal rows

For fixed `i`, the series with coefficient `n.choose i` is `X^i / (1 - X)^(i+1)`.
Multiplying its evaluations at `X` and `-X` gives `(-1)^i` times the same series at
`X^2`. The resulting alternating convolution, followed by the alternating partial sum
of a binomial row, gives the identity.
-/

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

open Finset PowerSeries

private noncomputable def chooseSeries (i : ℕ) : PowerSeries ℤ :=
  X ^ i * (invOneSubPow ℤ (i + 1)).val

private theorem coeff_chooseSeries (i n : ℕ) : coeff n (chooseSeries i) = (n.choose i : ℤ) := by
  rw [chooseSeries, coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
  by_cases h : i ≤ n
  · rw [ite_eq_left h, Nat.add_sub_of_le h]
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero]

private theorem rescale_invOneSubPow_mul (d : ℕ) :
    rescale (-1 : ℤ) (invOneSubPow ℤ d).val * (invOneSubPow ℤ d).val =
      expand 2 (by decide) (invOneSubPow ℤ d).val := by
  let u := invOneSubPow ℤ d
  let v : PowerSeries ℤ := u.val
  let e := expand (R := ℤ) 2 (by decide)
  let c : PowerSeries ℤ := (1 - X ^ 2) ^ d
  have hu : v * (1 - X) ^ d = 1 := by
    change u.val * (1 - X) ^ d = 1
    rw [← invOneSubPow_inv_eq_one_sub_pow ℤ d]
    exact u.val_inv
  have hv : rescale (-1 : ℤ) v * (1 + X) ^ d = 1 := by
    simpa only [map_mul, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] using
      congrArg (rescale (-1 : ℤ)) hu
  have he : e v * c = 1 := by
    simpa only [e, c, map_mul, map_pow, map_sub, map_one, expand_X] using congrArg e hu
  have hc : rescale (-1 : ℤ) v * v * c = 1 := by
    calc
      _ = (rescale (-1 : ℤ) v * (1 + X) ^ d) * (v * (1 - X) ^ d) := by
        dsimp only [c]
        rw [show (1 - X ^ 2 : PowerSeries ℤ) = (1 + X) * (1 - X) by ring, mul_pow]
        ring
      _ = 1 := by rw [hv, hu, mul_one]
  change rescale (-1 : ℤ) v * v = e v
  calc
    _ = (rescale (-1 : ℤ) v * v) * (e v * c) := by rw [he, mul_one]
    _ = (rescale (-1 : ℤ) v * v * c) * e v := by ring
    _ = _ := by rw [hc, one_mul]

private theorem rescale_chooseSeries_mul (i : ℕ) :
    rescale (-1 : ℤ) (chooseSeries i) * chooseSeries i =
      C ((-1 : ℤ) ^ i) * expand 2 (by decide) (chooseSeries i) := by
  unfold chooseSeries
  simp only [map_mul, map_pow, rescale_neg_one_X, expand_X]
  simp only [neg_pow (X : PowerSeries ℤ), map_neg, map_one]
  calc
    _ = (-1) ^ i * (X ^ i * X ^ i) *
          (rescale (-1 : ℤ) (invOneSubPow ℤ (i + 1)).val * (invOneSubPow ℤ (i + 1)).val) := by
      ring
    _ = _ := by
      rw [rescale_invOneSubPow_mul, ← mul_pow (X : PowerSeries ℤ) X, ← pow_two]
      ring

private theorem alternating_choose_convolution (i m : ℕ) :
    (∑ k ∈ range (2 * m + 1),
      (-1 : ℤ) ^ k * (k.choose i : ℤ) * ((2 * m - k).choose i : ℤ)) =
        (-1 : ℤ) ^ i * (m.choose i : ℤ) := by
  calc
    _ = coeff (2 * m) (rescale (-1 : ℤ) (chooseSeries i) * chooseSeries i) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_rescale, coeff_chooseSeries]
    _ = _ := by rw [rescale_chooseSeries_mul, coeff_C_mul, coeff_expand_mul, coeff_chooseSeries]

/-- **Alternating row sums of generalized Rascal numbers on even rows.** Write $R^{(j)}_{n,k}$ for
the number of binary words of length $n$ with exactly $k$ ones and at most $j$ ascents
(positions where a $0$ is immediately followed by a $1$). For natural numbers $j$ and $m$ with
$m \ge 1$, $\sum_{k=0}^{2m} (-1)^k R^{(j)}_{2m,k} = (-1)^j \binom{m-1}{j}$, and for $m = 0$ the
sum equals $1$.

This is the paper's formula with the convention $\binom{-1}{j} = (-1)^j$ at $m = 0$.

Source: Amelia Gibbs and Brian K. Miceli, "Two Combinatorial
Interpretations of Rascal Numbers", Theorem 23. -/
public theorem sum_rascalGen_alternating_even (j m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℤ) ^ k * (rascalGen j k (2 * m) : ℤ) =
      (-1 : ℤ) ^ j *
        (if m = 0 then (-1 : ℤ) ^ j else (Nat.choose (m - 1) j : ℤ)) := by
  have hsum : (∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k * (rascalGen j k (2 * m) : ℤ)) =
      ∑ i ∈ range (j + 1), (-1 : ℤ) ^ i * (m.choose i : ℤ) := by
    calc
      _ = ∑ k ∈ range (2 * m + 1), ∑ i ∈ range (j + 1),
          (-1 : ℤ) ^ k * (k.choose i : ℤ) * ((2 * m - k).choose i : ℤ) := by
        apply sum_congr rfl
        intro k hk
        rw [rascalGen_eq_sum j (2 * m) k (Nat.le_of_lt_succ (mem_range.mp hk)), mul_sum]
        simp only [mul_assoc]
      _ = _ := by rw [sum_comm]; simp only [alternating_choose_convolution]
  rw [hsum]
  cases m with
  | zero =>
    rw [ite_eq_left rfl, ← mul_pow]
    norm_num
    rw [sum_range_succ']
    simp
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
    exact Int.alternating_sum_range_choose_eq_choose

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
