/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchCounts

/-!
# Numeric offsets for the switch-network endpoints

After the variable rings come the input endpoints, then the layers in order, and finally the
output endpoints. The graph's vertex enumeration includes exactly one representative per retained
wire position, so the last offset is computed without enumerating the graph vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The graph vertex count before attaching the apex network. -/
def ringVertexCount : ℕ := 3 * (φ.usedVariables.map φ.ringSize).sum

/-- The first output endpoint follows all inputs and internal layers. -/
def apexOutputBase : ℕ := φ.ringVertexCount + φ.apexPorts.length +
  φ.apexNetwork.schedule.length * (φ.apexPorts.length - 1)

/-- The ordered dependent sum for variable vertices has the expected cardinality. -/
theorem variableVertices_length :
    (φ.usedVariableEnumeration.sigma (fun v => ringVertexEnumeration (φ.ringSize v))).entries.length
      = φ.ringVertexCount := by
  have h (vs : List φ.UsedVariable) :
      (vs.flatMap fun v => (ringVertexEnumeration (φ.ringSize v)).entries.map (Sigma.mk v)).length =
        3 * (vs.map φ.ringSize).sum := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
        List.sum_cons, ringVertexEnumeration_length, ih, Nat.mul_add]
  exact h φ.usedVariables

/-- The concrete layer enumeration contains exactly one fewer position than wires per layer. -/
theorem layerEnumeration_length : φ.layerEnumeration.entries.length =
    φ.apexNetwork.schedule.length * (φ.apexPorts.length - 1) :=
  φ.apexNetwork.orderedLayerVertices_length

/-- The vertex count used by the output tuple is the final base plus the number of outputs. -/
theorem reductionVertices_length_eq : φ.reductionVertices.entries.length =
    φ.apexOutputBase + φ.apexPorts.length := by
  simp only [reductionVertices, sum_length, variableVertices_length, fin_length,
    layerEnumeration_length, apexOutputBase]
  omega

/-- An input endpoint uses the offset immediately following the variable-ring vertices. -/
theorem reductionInput_numbering (i : Fin φ.apexPorts.length) :
    (φ.reductionVertices.numbering (.inr (.inl i))).val = φ.ringVertexCount + i.val := by
  unfold reductionVertices
  rw [sum_numbering_inr, sum_numbering_inl, fin_numbering_val, variableVertices_length]

/-- The label of an output endpoint uses the computed base of the final block. -/
theorem reductionOutput_numbering (i : Fin φ.apexPorts.length) :
    (φ.reductionVertices.numbering (.inr (.inr (.inr i)))).val = φ.apexOutputBase + i.val := by
  unfold reductionVertices
  rw [sum_numbering_inr, sum_numbering_inr, sum_numbering_inr, fin_numbering_val,
    variableVertices_length, fin_length, layerEnumeration_length]
  unfold apexOutputBase
  omega

/-- An interior vertex uses its exact position among the retained layer representatives. -/
theorem reductionLayer_numbering (x : φ.apexNetwork.LayerVertex) :
    (φ.reductionVertices.numbering (.inr (.inr (.inl x)))).val =
      φ.ringVertexCount + φ.apexPorts.length + (φ.layerEnumeration.numbering x).val := by
  unfold reductionVertices
  rw [sum_numbering_inr, sum_numbering_inr, sum_numbering_inl, variableVertices_length, fin_length]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
