/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BeukersDoubleIntegralDenominator

/-!
# Tests for Beukers's double integral

These examples apply `MetaMathlibExt.beukers_double_integral_denominator` to the diagonal
case `(1, 1)` and to the distinct exponents `(1, 3)` and `(3, 1)`. They check the value,
independent-endpoint convergence, integrability, and the rational denominator bound.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
Bulletin of the London Mathematical Society 11 (1979), no. 3, pp. 268–272, Lemma 1,
https://doi.org/10.1112/blms/11.3.268.
-/

open scoped Topology
open MeasureTheory Set

namespace MathlibExtTest.NumberTheory.BeukersDoubleIntegralDenominator

example : (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
    x ^ 1 * y ^ 1 / (1 - x * y)) = (riemannZeta 2).re - 1 := by
  simpa using (MetaMathlibExt.beukers_double_integral_denominator 1 1).2.2.1

example : (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
    x ^ 1 * y ^ 3 / (1 - x * y)) = 5 / 12 := by
  convert (MetaMathlibExt.beukers_double_integral_denominator 1 3).2.2.1 using 1;
    norm_num [Finset.sum_Icc_succ_top]

example : (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
    x ^ 3 * y ^ 1 / (1 - x * y)) = 5 / 12 := by
  convert (MetaMathlibExt.beukers_double_integral_denominator 3 1).2.2.1 using 1;
    norm_num [Finset.sum_Icc_succ_top]

example : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 1 * p.2 ^ 3 / (1 - p.1 * p.2))
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  exact (MetaMathlibExt.beukers_double_integral_denominator 1 3).1

example : Filter.Tendsto (fun p : ℝ × ℝ =>
    ∫ y in (0 : ℝ)..p.2, ∫ x in (0 : ℝ)..p.1, x ^ 1 * y ^ 3 / (1 - x * y))
    ((𝓝[<] (1 : ℝ)) ×ˢ (𝓝[<] (1 : ℝ))) (𝓝 (5 / 12)) := by
  have h : (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      x ^ 1 * y ^ 3 / (1 - x * y)) = 5 / 12 := by
    convert (MetaMathlibExt.beukers_double_integral_denominator 1 3).2.2.1 using 1;
      norm_num [Finset.sum_Icc_succ_top]
  simpa only [h] using (MetaMathlibExt.beukers_double_integral_denominator 1 3).2.1

example : ∃ q : ℚ, q = 5 / 12 ∧ 0 < q ∧
    (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      x ^ 1 * y ^ 3 / (1 - x * y)) = (q : ℝ) ∧
    q.den ∣ (Nat.lcmUpto 3) ^ 2 := by
  obtain ⟨q, hq, hI, hden⟩ :=
    (MetaMathlibExt.beukers_double_integral_denominator 1 3).2.2.2 (by decide)
  have h : (∫ y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      x ^ 1 * y ^ 3 / (1 - x * y)) = 5 / 12 := by
    convert (MetaMathlibExt.beukers_double_integral_denominator 1 3).2.2.1 using 1;
      norm_num [Finset.sum_Icc_succ_top]
  have heq : q = 5 / 12 := by
    apply Rat.cast_injective (α := ℝ)
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    exact hI.symm.trans h
  exact ⟨q, heq, hq, hI, hden⟩

end MathlibExtTest.NumberTheory.BeukersDoubleIntegralDenominator
