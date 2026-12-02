/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredArndt
import all MathlibExt.Combinatorics.Enumerative.ColoredArndt

/-!
# The generating function for colored Arndt compositions of fixed length

Removing the first descending pair gives a convolution in the weight. We reuse the pair
and singleton identities from the bivariate series, applying the polynomial constant-term
map to their coefficients while leaving the weight variable unchanged.
-/

namespace MetaMathlibExt

open PowerSeries coloredArndtGF_mul

private noncomputable def lengthSeries (k : ℕ) : PowerSeries ℤ :=
  mk fun n ↦ (coloredArndtCount n k : ℤ)

private noncomputable abbrev toInt := PowerSeries.map (Polynomial.constantCoeff (R := ℤ))

private lemma lengthSeries_zero : lengthSeries 0 = 1 := by
  ext n
  simp [lengthSeries, count_zero, coeff_one, Nat.cast_ite]

private lemma lengthSeries_one : lengthSeries 1 = toInt singleSeries := by
  ext n
  simp [lengthSeries, count_one, singleSeries, coeff_map]

private lemma lengthSeries_add_two (k : ℕ) :
    lengthSeries (k + 2) = toInt pairSeries * lengthSeries k := by
  ext n
  simp [lengthSeries, count_pair, coeff_mul, pairSeries, coeff_map, Nat.cast_sum, Nat.cast_mul]

private lemma pairSeries_mul :
    toInt pairSeries * ((1 - X) ^ 4 * (1 + X) ^ 3) = X ^ 3 * (X ^ 2 + X + 2) := by
  have h := congrArg toInt pair_mul
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, map_pow, map_X] at h
  rw [h]
  ac_rfl

private lemma lengthSeries_one_mul : lengthSeries 1 * (1 - X) ^ 2 = X := by
  rw [lengthSeries_one]
  have h := congrArg toInt single_mul
  simpa only [map_mul, map_sub, map_one, map_pow, map_X] using h

/-- **Generating function of colored Arndt compositions with $k$ parts.** For every $k \ge 0$,
let $C_k(x) = \sum_{n \ge 0} c(n, k)\, x^n$ in $\mathbb{Z}[[x]]$, where $c(n, k)$ is the number of
colored Arndt compositions of $n$ with $k$ parts. Then
$C_k(x)\, (1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor} =
x^{k + \lfloor k/2 \rfloor} (x^2 + x + 2)^{\lfloor k/2 \rfloor}$.

Equivalently, since $(1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor}$ has constant term $1$,
$C_k(x) = \frac{x^{k + \lfloor k/2 \rfloor} (x^2 + x + 2)^{\lfloor k/2 \rfloor}}
{(1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor}}$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 19 (`jis-2025-25.3.6-thm-19`). -/
public theorem coloredArndt_parts_mul (k : ℕ) :
    (PowerSeries.mk fun n => (coloredArndtCount n k : ℤ)) *
        ((1 - PowerSeries.X) ^ (2 * k) * (1 + PowerSeries.X) ^ (3 * (k / 2))) =
      PowerSeries.X ^ (k + k / 2) * (PowerSeries.X ^ 2 + PowerSeries.X + 2) ^ (k / 2) := by
  change lengthSeries k * _ = _
  induction k using Nat.twoStepInduction with
  | zero => simp [lengthSeries_zero]
  | one => simpa using lengthSeries_one_mul
  | more k ih _ =>
    rw [lengthSeries_add_two, show (k + 2) / 2 = k / 2 + 1 by omega,
      show 2 * (k + 2) = 2 * k + 4 by omega,
      show 3 * (k / 2 + 1) = 3 * (k / 2) + 3 by omega,
      show k + 2 + (k / 2 + 1) = k + k / 2 + 3 by omega,
      pow_add (1 - X) (2 * k) 4, pow_add (1 + X) (3 * (k / 2)) 3,
      pow_add X (k + k / 2) 3, pow_succ (X ^ 2 + X + 2) (k / 2)]
    calc
      _ = (toInt pairSeries * ((1 - X) ^ 4 * (1 + X) ^ 3)) *
          (lengthSeries k * ((1 - X) ^ (2 * k) * (1 + X) ^ (3 * (k / 2)))) := by ac_rfl
      _ = _ := by rw [pairSeries_mul, ih]; ac_rfl

end MetaMathlibExt
