/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LucasPolytopicNumber
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weighted difference of squared Lucas triangular numbers

For nondegenerate real Lucas parameters $(s,t)$ and every natural number $n$, the weighted
square difference between two consecutive Lucas triangular numbers follows from the column-two
Lucasnomial formula and the bracket recurrence. Summing these differences with weights
$t^{2(n-k)}$ for $1 \le k \le n$ gives the corresponding sum-of-cubes identity.

## References

* Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.6, pp. 1–19,
  Theorem 4, equation (6) (p. 9), and Theorem 5, equation (7) (pp. 9–10).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Orozco/oroz2.pdf
-/

namespace MetaMathlibExt

/-- **Weighted difference of consecutive squared Lucas triangular numbers.** Let $(s, t)$ be
nondegenerate Lucas parameters, with Lucas brackets $\{n\}_{s,t}$ and Lucasnomial coefficients
$\binom{n}{k}_{s,t}$. For every natural number $n$,
$$\binom{n+2}{2}_{s,t}^{2} - t^2 \binom{n+1}{2}_{s,t}^{2} =
\frac{\{n+2\}_{s,t} + t \{n\}_{s,t}}{s} \{n+1\}_{s,t}^{3}.$$

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 4
(`jis-2025-25.5.6-thm-4`). -/
public theorem lucasTriangular_sq_sub_sq (P : LucasParameters) (n : ℕ) :
    lucasnomial P (n + 2) 2 ^ 2 - P.t ^ 2 * lucasnomial P (n + 1) 2 ^ 2 =
      (lucasBracket P (n + 2) + P.t * lucasBracket P n) / P.s * lucasBracket P (n + 1) ^ 3 := by
  obtain ⟨hzero, hone⟩ := lucasBracket_zero_one P
  have htwo : lucasBracket P 2 = P.s := by
    simpa only [zero_add, hzero, hone, mul_one, mul_zero, add_zero] using lucasBracket_add_two P 0
  rw [lucasnomial_succ_two P (n + 1), lucasnomial_succ_two P n, htwo]
  field_simp [P.s_ne_zero]
  rw [lucasBracket_add_two P n]
  ring

/-- **Weighted sum of cubes of Lucas brackets.** Let $(s, t)$ be nondegenerate Lucas parameters,
with Lucas brackets $\{n\}_{s,t}$ and Lucasnomial coefficients $\binom{n}{k}_{s,t}$. For every
natural number $n$,
$$\sum_{k=1}^{n} t^{2(n-k)} \frac{\{k+1\}_{s,t} + t \{k-1\}_{s,t}}{s} \{k\}_{s,t}^{3} =
\binom{n+1}{2}_{s,t}^{2}.$$

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 5
(`jis-2025-25.5.6-thm-5`). -/
public theorem sum_cubes_eq_lucasTriangular_sq (P : LucasParameters) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n - k)) *
        ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) * lucasBracket P k ^ 3 =
      lucasnomial P (n + 1) 2 ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty,
      lucasnomial_eq_zero_of_lt P (by decide : 0 + 1 < 2)]
    norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hsum :
        (∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n + 1 - k)) *
          ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) *
            lucasBracket P k ^ 3) =
        P.t ^ 2 * (∑ k ∈ Finset.Icc 1 n, P.t ^ (2 * (n - k)) *
          ((lucasBracket P (k + 1) + P.t * lucasBracket P (k - 1)) / P.s) *
            lucasBracket P k ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := (Finset.mem_Icc.mp hk).2
      rw [show 2 * (n + 1 - k) = 2 + 2 * (n - k) by omega, pow_add]
      ring
    rw [hsum, ih]
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Nat.add_sub_cancel]
    linear_combination -lucasTriangular_sq_sub_sq P n

end MetaMathlibExt
