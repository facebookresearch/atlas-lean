/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasPolytopicNumber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted difference of squared Lucas triangular numbers

For nondegenerate real Lucas parameters $(s,t)$ and every natural number $n$, the weighted
square difference between two consecutive Lucas triangular numbers follows from the column-two
Lucasnomial formula and the bracket recurrence.

## References

* Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.6, pp. 1–19,
  Theorem 4, equation (6) (p. 9).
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

end MetaMathlibExt
