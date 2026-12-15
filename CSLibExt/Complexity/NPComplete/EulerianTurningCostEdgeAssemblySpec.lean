/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseBlockSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireChainSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeListSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCapRows

/-!
# The exact target edge list in emission order

The emitter appends the ring, clause, wire, spoke and cap blocks in that order. Their
individual numbering theorems identify the resulting list with the graph's edge enumeration,
including edges whose endpoint data coincide. No set operation is performed on the rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration
open Machine

variable {n : ℕ} (φ : TriangleFormula n)

-- The clause block printed by the six-field decoder.
def numberedClauseRows : List (ℕ × ℕ) := clauseBlocksRows φ.clauseNumberedBlocks

-- The canonical order of adjacent output caps.
def numberedCapRows : List (ℕ × ℕ) :=
  capRows φ.apexOutputBase (φ.apexPorts.length / 2)

-- The cap rows have exactly the terminal block of the edge enumeration.
theorem numberedCapRows_eq : φ.numberedCapRows =
    (List.finRange (φ.apexPorts.length / 2)).map
      (fun i => φ.printedEdge (.inr (.inr (.inr (.inr i))))) := by
  have hr (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  rw [numberedCapRows, capRows, ← hr, List.map_map]
  apply List.map_congr_left
  intro i _
  exact (φ.printedCap_eq i).symm

private theorem sum_entries {α β : Type} (A : OrderedEnumeration α) (B : OrderedEnumeration β) :
    (A.sum B).entries = A.entries.map Sum.inl ++ B.entries.map Sum.inr := rfl

-- These are equal lists of rows, not merely the same multiset of endpoints.
theorem edgeRows_eq_emittedBlocks : φ.numberedReduction.edgeRows =
    φ.variableRingRows ++ φ.numberedClauseRows ++ φ.numberedWireRows ++
      φ.numberedSpokeRows ++ φ.numberedCapRows := by
  rw [φ.edgeRows_eq_ring_append, numberedClauseRows, φ.clauseBlocksRows_numbered_eq,
    φ.numberedCapRows_eq]
  simp only [remainderEdgeRows, sum_entries, List.map_append, List.map_map, List.append_assoc]
  rfl

-- The output buffer starts with exactly the three core meaningful fields and a fixed budget.
theorem reductionData_eq_fields : φ.reductionData =
    (φ.apexOutputBase + φ.apexPorts.length, φ.numberedReduction.edgeRows,
      φ.numberedReduction.costRows, 0, 1) := by
  unfold reductionData NumberedGraph.instanceData
  exact congrArg (fun k : ℕ =>
    (k, φ.numberedReduction.edgeRows, φ.numberedReduction.costRows, 0, 1) :
      ℕ → TurningCostInstance) φ.reductionVertices_length_eq

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
