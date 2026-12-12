/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RoundedShiftedFractionResiduesShiftedFloorResidueCountDivTendsto

/-!
# Tests for limiting densities of shifted floor residue counts

These examples specialize both residue branches at modulus three with positive shift and
offset. They also cover both branches with zero shift and positive offset.

## References

- Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Corollary 38
  (`jis-2024-24.2.5-cor-38`).
-/

namespace MathlibExtTest.NumberTheory
namespace RoundedShiftedFractionResiduesShiftedFloorResidueCountDivTendsto

open Filter Topology MetaMathlibExt

example : Tendsto (fun n : ℕ =>
    (shiftedFloorResidueCount n (1 / 2) (1 / 4) 1 3 : ℝ) / n) atTop
    (𝓝 (-1 + ∫ x in (0 : ℝ)..1, (1 - x) * x ^ (-(1 / 2 : ℝ)) / (1 - x ^ 3))) := by
  have h := shiftedFloorResidueCount_div_tendsto 1 3 (by norm_num) (by norm_num)
    (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

example : Tendsto (fun n : ℕ =>
    (shiftedFloorResidueCount n (1 / 2) (1 / 4) 2 3 : ℝ) / n) atTop
    (𝓝 (∫ x in (0 : ℝ)..1, (1 - x) * x ^ (1 / 2 : ℝ) / (1 - x ^ 3))) := by
  have h := shiftedFloorResidueCount_div_tendsto 2 3 (by norm_num) (by norm_num)
    (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

example : Tendsto (fun n : ℕ =>
    (shiftedFloorResidueCount n 0 (1 / 2) 1 3 : ℝ) / n) atTop
    (𝓝 (∫ x in (0 : ℝ)..1, (1 - x) / (1 - x ^ 3))) := by
  simpa using shiftedFloorResidueCount_div_tendsto 1 3 (by norm_num) (by norm_num)
    0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (fun n : ℕ =>
    (shiftedFloorResidueCount n 0 (1 / 2) 3 3 : ℝ) / n) atTop
    (𝓝 (∫ x in (0 : ℝ)..1, (1 - x) * x ^ 2 / (1 - x ^ 3))) := by
  have h := shiftedFloorResidueCount_div_tendsto 3 3 (by norm_num) (by norm_num)
    0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  norm_num

end RoundedShiftedFractionResiduesShiftedFloorResidueCountDivTendsto
end MathlibExtTest.NumberTheory
