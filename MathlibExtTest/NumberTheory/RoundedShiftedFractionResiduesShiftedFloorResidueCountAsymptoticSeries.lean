/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticSeries

/-!
# Tests for shifted floor residue count asymptotics

At shift `1 / 4` and offset `3 / 4`, admissibility holds for every `n ≥ 3`.
The examples apply the series estimate to residue `2` modulo `5` and residue `3`
modulo `3`, covering `r < m` and `r = m` with positive shift and offset.
The corresponding counts at `n = 12` are `2` and `1`.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 34 (`jis-2024-24.2.5-cor-34`).
-/

namespace MathlibExtTest.NumberTheory
namespace RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticSeries

open MetaMathlibExt

example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(shiftedFloorResidueCount n (1 / 4) (3 / 4) 2 5 : ℝ) -
      n * ∑' i : ℕ, (1 / (2 + (i : ℝ) * 5 - 1 / 4) -
        1 / (2 + 1 + (i : ℝ) * 5 - 1 / 4))| ≤ C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := shiftedFloorResidueCount_asymptotic_series 2 5 (by norm_num)
    (by norm_num) (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact hC n (by omega) (by linarith)

example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    |(shiftedFloorResidueCount n (1 / 4) (3 / 4) 3 3 : ℝ) -
      n * ∑' i : ℕ, (1 / (3 + (i : ℝ) * 3 - 1 / 4) -
        1 / (3 + 1 + (i : ℝ) * 3 - 1 / 4))| ≤ C * Real.sqrt n := by
  obtain ⟨C, hC⟩ := shiftedFloorResidueCount_asymptotic_series 3 3 (by norm_num)
    (by norm_num) (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact hC n (by omega) (by linarith)

example : shiftedFloorResidueCount 12 (1 / 4) (3 / 4) 2 5 = 2 := by
  have h := shiftedFloorResidueCount_eq_card_filter_nat_div 12 45 1 4 (by norm_num)
    (3 / 4) (by norm_num) 2 5
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h
  exact h.trans (by decide)

example : shiftedFloorResidueCount 12 (1 / 4) (3 / 4) 3 3 = 1 := by
  have h := shiftedFloorResidueCount_eq_card_filter_nat_div 12 45 1 4 (by norm_num)
    (3 / 4) (by norm_num) 3 3
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h
  exact h.trans (by decide)

end RoundedShiftedFractionResiduesShiftedFloorResidueCountAsymptoticSeries
end MathlibExtTest.NumberTheory
