/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RectangularGrid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open RectangularGrid Set BoxIntegral Filter
open scoped Topology

private def rect : Box (Fin 2) := ⟨0, ![2, 3], fun i => by fin_cases i <;> norm_num⟩

-- Two-by-three subdivision, counting the cells and including the otherwise omitted lower corner.
example : ∃ π : Prepartition rect, π.boxes.card = 6 ∧
    ∃ J ∈ π, (0 : Fin 2 → ℝ) ∈ Box.Icc J := by
  obtain ⟨π, -, hnum, -, hcov⟩ := exists_partition_of_counts rect ![2, 3]
    (fun i => by fin_cases i <;> decide)
  obtain ⟨J, hJ, h0⟩ := mem_iUnion₂.mp (hcov rect.lower_mem_Icc)
  refine ⟨π, ?_, J, hJ, h0⟩
  simpa [Fin.prod_univ_two] using hnum

-- The long side is not an integer multiple of the requested mesh of two.
example : ∃ π : Prepartition rect, π.IsPartition ∧
    ∀ J ∈ π, ∀ i, 1 ≤ J.upper i - J.lower i ∧ J.upper i - J.lower i ≤ 2 := by
  obtain ⟨π, hπ, hw, -⟩ := exists_partition_side_between rect (δ := 2) (by norm_num)
    (fun i => by fin_cases i <;> norm_num [rect])
  exact ⟨π, hπ, by simpa using hw⟩

-- At every sufficiently small mesh the full closed rectangle is recovered, not just its interior.
example : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s : Finset (Box (Fin 2)),
    (0 : Fin 2 → ℝ) ∈ ⋃ J ∈ s, Box.Icc J ∧ ∀ J ∈ s, δ / 2 ≤ J.upper 0 - J.lower 0 := by
  filter_upwards [eventually_closed_rectangle_partition rect] with δ hδ
  obtain ⟨s, heq, -, hw⟩ := hδ
  exact ⟨s, heq.symm ▸ rect.lower_mem_Icc, fun J hJ => (hw J hJ 0).1⟩
