/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Parameterized.PermutationConsensusKernel

/-! Tests for the proof that a polynomial kernel for CLOSEST gives `NP ⊆ coNP/poly`: the exact
type of the retired target, the row functions on small inputs, the word-list decoder on valid,
empty and malformed words, and the membership test. -/

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory

/-- The retired target is available at its original type for every metric. -/
example (m : Metric) : HasPolynomialKernel m .closest →
    NP ⊆ WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted.coNPPoly :=
  closest_kernel_implies_advice m

/-- The ordered-framed breakpoint metric is covered, as are all four move metrics. -/
example : HasPolynomialKernel .breakpoint .closest →
    NP ⊆ WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted.coNPPoly :=
  closest_kernel_implies_advice _

example : (∀ k : Move, HasPolynomialKernel (.moves k) .closest →
    NP ⊆ WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted.coNPPoly) :=
  fun k => closest_kernel_implies_advice (.moves k)

namespace Machine

/-- The forcing rows for zero variables: the two constant rows, the four pair rows and the two
singleton rows, in this order. -/
example : forcingRowsFn [] =
    [[false, false, false, false], [true, true, true, true],
     [true, true, false, false], [false, false, true, true],
     [false, false, true, true], [true, true, false, false],
     [false, true, false, false], [false, false, false, true]] := by decide

/-- One variable adds a singleton row at position `4 * 0 + 2`. -/
example : (forcingRowsFn [true]).length = 2 + 8 + 1 + 2 := by decide

/-- A clause row is the slot blocks of the clause followed by the fixed tail. -/
example : clauseRowsFn [[true, false], [false, true]] =
    [[true, false, true, false, true, false, true, false],
     [false, false, false, false, true, false, true, false]] := by decide

/-- The cube word of a bit pair exchanges the letters of the set bits only. -/
example : cubeWord [true, false] = [2, 1, 3, 4] ∧ cubeWord [] = [] := by decide

example : cubeRowsFn [[false], [true]] = [[1, 2], [2, 1]] := by decide

/-- The ladder word of the empty row and of a one-bit row. -/
example : ladderRowsFn [[], [true]] = [[1, 2], [1, 4, 2, 3]] := by decide

/-- The OR-composition of no formulas is the single empty clause. -/
example : composeRows [] = [[]] := by decide

/-- One empty formula is padded to two, tagged by one selector slot each. -/
example : composeRows [[false, false]] =
    [[true, false, false, true, false, true], [true, true, false, true, false, true]] := by decide

end Machine

namespace KernelToAdvice

/-- The empty word list is the empty code. -/
example : decodeWordsFn [] = [] := by decide

/-- A word list round-trips through its code, including an empty word. -/
example : decodeWordsFn (bitEncode ([[true], [], [false, true]] : List (List Bool))) =
    [[true], [], [false, true]] := by
  simp [decodeWordsFn_encode]

/-- The code of a single empty word is one terminator. -/
example : decodeWordsFn [false] = [[]] := by decide

/-- A frame that never terminates is not a code. -/
example : decodeWordsFn [true, true, true] = [] := by decide

/-- A word whose bits are not triples is not a code. -/
example : decodeWordsFn [true, false, false] = [] := by decide

/-- Membership holds exactly for listed words. -/
example : memFn ([true], [[false], [true]]) = true ∧ memFn ([], []) = false ∧
    memFn ([true, false], [[true]]) = false := by decide

end KernelToAdvice

end Cslib.Complexity.PermutationConsensus
