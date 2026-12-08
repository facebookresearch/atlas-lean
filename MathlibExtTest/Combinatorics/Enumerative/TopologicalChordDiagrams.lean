/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import Mathlib.Tactic.NormNum

/-!
# Tests for the genus of partial chord diagrams and the Harer–Zagier series

Concrete positive and negative checks of every definition in
`MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams`: the crossing diagram
`(0, 2), (1, 3)` of genus `1`, the nested diagram `(0, 3), (1, 2)` of genus `0`, diagrams on `3`
vertices with one chord or none, the boundary count against `MetaMathlibExt.cycleQuotientCount`,
the genus against `MetaMathlibExt.setPartitionGenus`, the counts `c_g(m)` against
`MetaMathlibExt.partitionGenusCount` and their series, `κ_g(n)` for `g ≤ 3`, the central binomial
series and the Harer–Zagier series.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Enumerative.TopologicalChordDiagrams

open MetaMathlibExt MetaMathlibExt.HarerZagier

/-- The crossing diagram with chords `(0, 2)` and `(1, 3)`. -/
def crossing : PartialChordDiagram (2 * 2) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

/-- The nested diagram with chords `(0, 3)` and `(1, 2)`. -/
def nested : PartialChordDiagram (2 * 2) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

/-- The diagram on `3` vertices with the single chord `(0, 2)`. -/
def single : PartialChordDiagram 3 :=
  ⟨Equiv.swap 0 2, by decide⟩

/-- The diagram on `3` vertices with no chord. -/
def empty3 : PartialChordDiagram 3 :=
  ⟨1, by decide⟩

/-! ### Chords, boundary components and genus -/

example : crossing.arcCount = 2 := by decide
example : crossing.arcCount ≠ 1 := by decide
example : single.arcCount = 1 := by decide
example : empty3.arcCount = 0 := by decide
example : single.arcCount ≤ 3 := single.arcCount_le

example : crossing.boundaryPerm 0 = 3 := by decide
example : nested.boundaryPerm 0 = 0 := by decide
example : crossing.boundaryPerm ≠ 1 := by decide

example : crossing.boundaryCount = 1 := by decide
example : nested.boundaryCount = 3 := by decide
example : single.boundaryCount = 2 := by decide
example : empty3.boundaryCount = 1 := by decide

example : cycleQuotientCount crossing.boundaryPerm = 1 := by
  rw [← PartialChordDiagram.boundaryCount_eq_cycleQuotientCount]
  decide

example : cycleQuotientCount nested.boundaryPerm = 3 := by
  rw [← PartialChordDiagram.boundaryCount_eq_cycleQuotientCount]
  decide

example : cycleQuotientCount nested.boundaryPerm ≠ 1 := by
  rw [← PartialChordDiagram.boundaryCount_eq_cycleQuotientCount]
  decide

example : crossing.genus = 1 := by decide
example : nested.genus = 0 := by decide
example : single.genus = 0 := by decide
example : empty3.genus = 0 := by decide
example : crossing.genus ≠ 0 := by decide

example : setPartitionGenus crossing.1 = 1 := by
  rw [← PartialChordDiagram.genus_eq_setPartitionGenus]
  decide

example : setPartitionGenus nested.1 = 0 := by
  rw [← PartialChordDiagram.genus_eq_setPartitionGenus]
  decide

example : empty3.genus = 0 :=
  (PartialChordDiagram.genus_eq_setPartitionGenus empty3).trans (setPartitionGenus_one 3)

/-! ### Counts of linear chord diagrams and their series -/

example : chordCount 1 2 = 1 := by decide +kernel
example : chordCount 0 2 = 2 := by decide +kernel
example : chordCount 0 1 = 1 := by decide +kernel
example : chordCount 1 1 = 0 := by decide +kernel
example : chordCount 0 0 = 1 := by decide +kernel

example : partitionGenusCount (2 * 2) (Multiset.replicate 2 2) 1 = 1 := by
  rw [← chordCount_eq_partitionGenusCount]
  decide +kernel

example : partitionGenusCount (2 * 2) (Multiset.replicate 2 2) 0 = 2 := by
  rw [← chordCount_eq_partitionGenusCount]
  decide +kernel

example : PowerSeries.coeff 2 (chordSeries 0) = 2 := by
  rw [chordSeries, PowerSeries.coeff_mk]
  norm_num [show chordCount 0 2 = 2 by decide +kernel]

example : PowerSeries.coeff 2 (chordSeries 1) = 1 := by
  rw [chordSeries, PowerSeries.coeff_mk]
  norm_num [show chordCount 1 2 = 1 by decide +kernel]

example : PowerSeries.coeff 1 (chordSeries 1) = 0 := by
  rw [chordSeries, PowerSeries.coeff_mk]
  norm_num [show chordCount 1 1 = 0 by decide +kernel]

/-! ### The coefficients `κ_g(n)` -/

example : kappa 1 2 = 1 := by decide +kernel
example : kappa 1 3 = 0 := by decide +kernel
example : kappa 2 4 = 21 := by decide +kernel
example : kappa 2 5 = 105 := by decide +kernel
example : kappa 2 3 = 0 := by decide +kernel
example : kappa 2 6 = 0 := by decide +kernel
example : kappa 3 7 = 18018 := by decide +kernel
example : kappa 0 2 = 0 := by decide +kernel

example : kappa 4 7 = 0 := kappa_eq_zero_of_lt (by norm_num)
example : kappa 4 12 = 0 := kappa_eq_zero_of_le (by norm_num)
example : 0 < kappa 5 12 := kappa_pos (by norm_num) (by norm_num) (by norm_num)
example : 0 ≤ kappa 7 3 := kappa_nonneg 7 3

/-! ### The central binomial series and the Harer–Zagier series -/

example : PowerSeries.coeff 2 centralBinomSeries = 6 := by
  rw [centralBinomSeries, PowerSeries.coeff_mk]
  norm_num [show Nat.centralBinom 2 = 6 by decide]

example : PowerSeries.coeff 2 centralBinomSeries ≠ 16 := by
  rw [centralBinomSeries, PowerSeries.coeff_mk]
  norm_num [show Nat.centralBinom 2 = 6 by decide]

example : chordFormula 1 = PowerSeries.X ^ 2 * centralBinomSeries ^ 5 := by
  simp [chordFormula, show kappa 1 2 = 1 by decide +kernel]

example : chordFormula 0 = 0 := by
  simp [chordFormula]

end MathlibExtTest.Combinatorics.Enumerative.TopologicalChordDiagrams
