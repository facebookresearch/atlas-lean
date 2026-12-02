/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredArndt
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# The generating function for total colored Arndt compositions

Evaluating the part-counting variable at one replaces each polynomial coefficient by the
sum of its coefficients, so the bivariate identity specializes to the total-count identity.

## References

* Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt Compositions
  with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer Sequences
  28 (2025), Article 25.3.6, Corollary 18 (p. 17). We use their specialization of Theorem 17
  at `y = 1`.
-/

namespace MetaMathlibExt

private theorem map_coloredArndtGF_at_one :
    PowerSeries.map (Polynomial.evalRingHom (1 : ℤ)) coloredArndtGF =
      PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), (coloredArndtCount n k : ℤ) := by
  ext n
  simp [coloredArndtGF, map_sum]

/-- **Generating function for the total number of colored Arndt compositions.** For $n \ge 0$ let
$c(n, k)$ be the number of colored Arndt compositions of $n$ with $k$ parts, and let
$c(n) = \sum_{k=0}^{n} c(n, k)$ be the total number of colored Arndt compositions of $n$ (so
$c(0) = 1$, counting the empty composition). Then, in the ring $\mathbb{Z}[[x]]$ of formal power
series,
$$\Big(\sum_{n \ge 0} c(n) x^n\Big) (1 - x - 3x^2 + x^3 + 2x^4 - 4x^5 - x^6 + x^7) =
(1 - x)^2 (1 + x)^3 (1 - x + x^2).$$

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Corollary 18 (`jis-2025-25.3.6-cor-18`). -/
public theorem coloredArndt_total_mul :
    (PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), (coloredArndtCount n k : ℤ)) *
        (1 - PowerSeries.X - 3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 -
          4 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7) =
      (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 3 *
        (1 - PowerSeries.X + PowerSeries.X ^ 2) := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))) coloredArndtGF_mul
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, map_add, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
    map_coloredArndtGF_at_one] at h
  convert h using 1 <;> ring

end MetaMathlibExt
