/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecoder
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReductionData

/-!
# The fully specified bitstring transformation

Decode 3SAT inputs with exactly the canonical width and encoding checks. Invalid inputs map to
an invalid output. A valid empty formula maps to a one-vertex yes-instance. Otherwise use the
canonical graph tuple for the prepared formula. The correctness theorem here applies to all
input bitstrings; the running time of a machine for the transformation is a separate question.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding ClausePreparation

/- The known yes-instance for a prepared formula with no clauses. -/
def emptyFormulaData : TurningCostInstance := (1, [], [], 0, 1)

theorem emptyFormulaData_valid : emptyFormulaData.WellFormed := by
  simp [emptyFormulaData, TurningCostInstance.WellFormed, TurningCostInstance.EdgesValid]

/- A single vertex and no edges is connected and its empty circuit has zero cost. -/
theorem emptyFormulaData_accepts :
    zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode emptyFormulaData) = true := by
  classical
  unfold zeroOneEulerianTurningCostMaxDegreeEightDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  let h := emptyFormulaData_valid
  let G := emptyFormulaData.multigraph h.1
  have hd (v : Fin emptyFormulaData.1) : G.degree v = 0 := by
    rw [degree_eq_ncard_inc]
    have he : {e | G.Inc v e} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun e => Fin.elim0 e)
    rw [he, Set.ncard_empty]
  have hm : G.maxDegree ≤ 8 := by
    rw [EdgeIndexedMultigraph.maxDegree]
    exact Finset.sup_le fun v _ => hd v ▸ Nat.zero_le 8
  let root : Fin emptyFormulaData.1 := ⟨0, by decide⟩
  have hc : G.underlying.Connected := by
    refine (G.underlying.connected_iff_exists_forall_reachable).mpr ⟨root, fun v => ?_⟩
    have he : v = root := Fin.eq_zero v
    rw [he]
  refine ⟨by simp [emptyFormulaData, TurningCostInstance.IsZeroOne], ⟨h.1, hm⟩,
    h, ⟨hc, fun v => ⟨0, by rw [hd]⟩⟩, root, .nil root, ?_, ?_⟩
  · exact ⟨List.nodup_nil, fun e => Fin.elim0 e⟩
  · exact zero_le

/- The empty bitstring is not an encoding of a turning-cost tuple. -/
theorem turningCostDec_rejects_empty : zeroOneEulerianTurningCostMaxDegreeEightDec [] = false := by
  rfl

/-- **Canonical degree-eight turning-cost transformation.**
A bitstring that does not decode to a canonical CNF formula, or decodes to one with a clause
of more than three literals, maps to the empty bitstring, which the target rejects. Otherwise
prepare the clauses as triangles. If none remain, encode the one-vertex instance
`(1, [], [], 0, 1)` with no edges and bound zero. Otherwise encode the numbered instance data
of the triangles' degree-eight reduction graph.

Source: The graph construction follows [Ellis-Monaghan et al., *DNA origami
and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. The bitstring conventions are introduced
here. -/
def sat3TurningCostBits (x : List Bool) : List Bool :=
  match prepareTriangleBits x with
  | none => []
  | some ⟨_, φ⟩ =>
    if φ.isEmpty then bitEncode emptyFormulaData else bitEncode φ.reductionData

/-- **The graph transformation preserves 3SAT acceptance.**
For every bitstring `x`, the zero-cost problem on maximum degree eight
(`zeroOneEulerianTurningCostMaxDegreeEightDec`) accepts `sat3TurningCostBits x` exactly when
canonical 3SAT (`sat3Dec`) accepts `x`. This includes bitstrings that fail to decode and
formulas with a clause wider than three literals.

Source: The graph construction follows [Ellis-Monaghan et al., *DNA origami
and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. The all-bitstring equivalence is derived
here. -/
theorem sat3TurningCostBits_accepts_iff (x : List Bool) :
    zeroOneEulerianTurningCostMaxDegreeEightDec (sat3TurningCostBits x) = true ↔
      sat3Dec x = true := by
  rw [sat3Dec_eq_true_iff_prepareTriangleBits]
  cases he : prepareTriangleBits x with
  | none => simp [sat3TurningCostBits, he, turningCostDec_rejects_empty]
  | some p =>
    obtain ⟨n, φ⟩ := p
    -- The functional convention for a valid empty formula is a fixed yes-instance.
    cases hφ : φ with
    | nil => simp [sat3TurningCostBits, he, hφ, emptyFormulaData_accepts]
    | cons t ts =>
      simpa [sat3TurningCostBits, he, hφ] using
        (TriangleFormula.reductionData_accepts_iff (t :: ts) (by simp))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
