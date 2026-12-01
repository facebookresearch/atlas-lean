/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mantel–Haenszel fixed-margin formulas for one table

This module gives the null expectation and variance formulas for the exposed-case count and the
observed-minus-expected identity when the table total is positive. For a table with real entries,
positive row and column margins, and total `T > 1`, the corrected chi-square based on that
expectation and variance equals the cross-product formula. The algebraic identity also applies
to real cell entries that are not counts, provided the same margin hypotheses hold.

## References

* Nathan Mantel and William Haenszel, *Statistical Aspects of the Analysis of Data From
  Retrospective Studies of Disease*, J. Natl. Cancer Inst. 22 (1959), 719–748. The unnumbered
  single-table corrected chi-square identity is on p. 734, in “Statistical Procedures for Factor
  Control”; the expectation and variance formulas are in the same paragraph.
  https://pubmed.ncbi.nlm.nih.gov/13655060/
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted

/-- The fixed-margin null expectation `E(A) = N₁ M₁ / T = (A + B)(A + C) / (A + B + C + D)` of the
exposed-case count of a 2 × 2 table. It is meaningful when the total `T` is positive; if `T = 0`,
Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def expectedCount (A B C D : ℝ) : ℝ :=
  (A + B) * (A + C) / (A + B + C + D)

/-- The fixed-margin null variance `V(A) = N₁ N₂ M₁ M₂ / (T² (T - 1))` of the exposed-case count of
a 2 × 2 table. It is meaningful when `T > 1`; if `T = 0` or `T = 1`, Lean's convention `x / 0 = 0`
makes the value `0`. -/
noncomputable def countVariance (A B C D : ℝ) : ℝ :=
  (A + B) * (C + D) * (A + C) * (B + D) /
    ((A + B + C + D) ^ 2 * (A + B + C + D - 1))

/-- **Observed minus expected** (Mantel and Haenszel 1959, pp. 734 and 736). For a 2 × 2 table
with real cells `A, B, C, D` and positive total `T = A + B + C + D`,
`A - (A + B)(A + C) / T = (A D - B C) / T`.

Source: Mantel and Haenszel (1959), p. 736. -/
public theorem sub_expectedCount {A B C D : ℝ} (hT : 0 < A + B + C + D) :
    A - expectedCount A B C D = (A * D - B * C) / (A + B + C + D) := by
  rw [expectedCount, eq_div_iff hT.ne', sub_mul, div_mul_cancel₀ _ hT.ne']
  ring

/-- **Single-table corrected chi-square** (Mantel and Haenszel 1959, p. 734). For a 2 × 2 table
with real cells `A, B, C, D`, positive margins `A + B`, `C + D`, `A + C`, `B + D` and total
`T = A + B + C + D > 1`,
`(|A - E(A)| - 1/2)² / V(A) = (|A D - B C| - T/2)² (T - 1) / ((A + B)(C + D)(A + C)(B + D))`.

Source: Mantel and Haenszel (1959), p. 734. -/
public theorem correctedChiSquare_eq {A B C D : ℝ} (hN₁ : 0 < A + B) (hN₂ : 0 < C + D)
    (hM₁ : 0 < A + C) (hM₂ : 0 < B + D) (hT : 1 < A + B + C + D) :
    (|A - expectedCount A B C D| - 1 / 2) ^ 2 / countVariance A B C D =
      (|A * D - B * C| - (A + B + C + D) / 2) ^ 2 * (A + B + C + D - 1) /
        ((A + B) * (C + D) * (A + C) * (B + D)) := by
  have hTpos : 0 < A + B + C + D := zero_lt_one.trans hT
  rw [sub_expectedCount hTpos, abs_div, abs_of_pos hTpos, countVariance]
  field_simp [hN₁.ne', hN₂.ne', hM₁.ne', hM₂.ne', hTpos.ne', (sub_pos.mpr hT).ne']

end WantedExt.Biology.StatisticalGenetics.MantelHaenszelWanted
