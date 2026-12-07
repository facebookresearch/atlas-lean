/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountOneAsymptoticSeries

/-!
# Tests for the shifted floor residue series asymptotic

These tests specialize the asymptotic to positive shifts and offsets, with moduli two and three.
The admissibility condition starts at `n = 2`; the second specialization attains equality there.
A finite count includes both residue values `1` and `4`.

## References

- Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Corollary 35
  (`jis-2024-24.2.5-cor-35`).
-/

namespace MathlibExtTest.NumberTheory

namespace RoundedShiftedFractionResiduesShiftedFloorResidueCountOneAsymptoticSeries

open MetaMathlibExt

example : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |(shiftedFloorResidueCount n (1 / 2) (3 / 4) 1 3 : ℝ) -
      (-(1 / 2 : ℝ) * n / (1 - 1 / 2) +
        n * ∑' i : ℕ, (1 / (1 + (i : ℝ) * 3 - 1 / 2) - 1 / (2 + (i : ℝ) * 3 - 1 / 2)))| ≤
      C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := shiftedFloorResidueCount_one_asymptotic_series 3 (by norm_num)
    (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n hn => hC n (by omega) ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

example : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |(shiftedFloorResidueCount n (1 / 4) (1 / 2) 1 2 : ℝ) -
      (-(1 / 4 : ℝ) * n / (1 - 1 / 4) +
        n * ∑' i : ℕ, (1 / (1 + (i : ℝ) * 2 - 1 / 4) - 1 / (2 + (i : ℝ) * 2 - 1 / 4)))| ≤
      C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := shiftedFloorResidueCount_one_asymptotic_series 2 (by norm_num)
    (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n hn => hC n (by omega) ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

example : shiftedFloorResidueCount 12 (1 / 2) (3 / 4) 1 3 = 6 := by
  have h := shiftedFloorResidueCount_eq_card_filter_nat_div 12 45 2 4 (by norm_num)
    (3 / 4) (by norm_num) 1 3
  norm_num at h
  exact h.trans (by decide)

end RoundedShiftedFractionResiduesShiftedFloorResidueCountOneAsymptoticSeries

end MathlibExtTest.NumberTheory
