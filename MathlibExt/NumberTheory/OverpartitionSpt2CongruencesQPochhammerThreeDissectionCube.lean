/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPhiDissection

/-!
# Three-dissection of the cube of Euler's product

For complex `q` with `‖q‖ < 1`, this module proves the three-dissection of
`qPochhammerInfRaw q q ^ 3` by multiplying the dissections of `f₁² / f₂` and `f₁ f₂`.

## References

Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/

namespace MetaMathlibExt

open QPochhammer

private theorem diagonal_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfRaw q q ≠ 0 := by
  rw [qPochhammerInfRaw_eq_tprod]
  simp only [sub_eq_add_neg, ← neg_mul]
  apply tprod_one_add_ne_zero_of_summable
  · intro n hn
    have he : 1 = q ^ (n + 1) := by
      apply sub_eq_zero.mp
      simpa only [pow_succ', sub_eq_add_neg, neg_mul] using hn
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
    rw [← he, norm_one] at hlt
    exact lt_irrefl _ hlt
  · simpa only [norm_mul, norm_neg, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖q‖

@[expose] public section

/--
**The 3-dissection of $f_1^3$ for complex $q$.** Let $q$ be a complex number with $|q| < 1$, and
for $k \ge 1$ let $f_k = (q^k; q^k)_\infty = \prod_{m \ge 1} (1 - q^{km})$ be the raw infinite
q-Pochhammer product with $a = q^k$ and base $q^k$. Then

$$
f_1^3 = \frac{f_6 f_9^6}{f_3 f_{18}^3} + 4 q^3 \frac{f_3^2 f_{18}^6}{f_6^2 f_9^3} - 3 q f_9^3.
$$

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/
public theorem qPochhammer_three_dissection_cube (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfRaw q q ^ 3 =
      qPochhammerInfRaw (q ^ 6) (q ^ 6) *
          qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 6 /
        (qPochhammerInfRaw (q ^ 3) (q ^ 3) *
          qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 3) +
      4 * q ^ 3 * qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 2 *
          qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 6 /
        (qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 2 *
          qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 3) -
      3 * q * qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 3 := by
  let f (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := by
    apply diagonal_ne_zero
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have n₂ := hn 2 (by decide)
  have n₃ := hn 3 (by decide)
  have n₆ := hn 6 (by decide)
  have n₉ := hn 9 (by decide)
  have n₁₈ := hn 18 (by decide)
  have hphi := ramanujanPhi_neg_dissection q hq
  have hprod := qPochhammer_three_dissection_product_one_two q hq
  suffices h : f 1 ^ 3 = f 6 * f 9 ^ 6 / (f 3 * f 18 ^ 3) +
    4 * q ^ 3 * f 3 ^ 2 * f 18 ^ 6 / (f 6 ^ 2 * f 9 ^ 3) - 3 * q * f 9 ^ 3 by
    simpa only [f, pow_one] using h
  calc
    f 1 ^ 3 = (f 1 ^ 2 / f 2) * (f 1 * f 2) := by
      field_simp
    _ = (f 9 ^ 2 / f 18 - 2 * q * f 3 * f 18 ^ 2 / (f 6 * f 9)) *
        (f 6 * f 9 ^ 4 / (f 3 * f 18 ^ 2) - q * f 9 * f 18 -
          2 * q ^ 2 * f 3 * f 18 ^ 4 / (f 6 * f 9 ^ 2)) := by
      simpa only [f, pow_one] using congrArg₂ (· * ·) hphi hprod
    _ = _ := by
      field_simp
      ring

end

end MetaMathlibExt
