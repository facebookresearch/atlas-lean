/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReductionDegrees
public import CSLibExt.Computability.Complexity.PolynomialEncoding.OrderedEnumeration

/-!
# Ordered enumerations for the reduction graph

The names of vertices and edges are dense positions in explicit lists, with ring names first
and apex names afterward. Parallel edges occur at distinct positions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The used variables, retaining the already chosen order of the compact variable labels. -/
def usedVariableEnumeration : OrderedEnumeration φ.UsedVariable :=
  ⟨φ.usedVariables, φ.usedVariables_nodup, φ.mem_usedVariables⟩

/-- Order the junction vertices first, then the two terminals at each position. -/
def ringVertexEnumeration (m : ℕ) : OrderedEnumeration (JunctionRingVertex m) :=
  (fin m).sum ((fin m).prod bool)

/-- Order the parallel rails first, then the two terminal edges at each position. -/
def ringEdgeEnumeration (m : ℕ) : OrderedEnumeration (JunctionRingEdge m) :=
  ((fin m).prod (fin 3)).sum ((fin m).prod bool)

/-- Order the retained representatives of the switch layers by layer and wire. -/
def layerEnumeration : OrderedEnumeration φ.apexNetwork.LayerVertex :=
  ((fin φ.apexNetwork.schedule.length).prod (fin φ.apexPorts.length)).filter
    (fun p => p.2 ≠ (φ.apexNetwork.schedule.get p.1).2)

/-- Order the graph vertices by variable and ring position; then by input, layer, and output. -/
def reductionVertices : OrderedEnumeration φ.ReductionVertex :=
  (φ.usedVariableEnumeration.sigma (fun v => ringVertexEnumeration (φ.ringSize v))).sum
    ((fin φ.apexPorts.length).sum (φ.layerEnumeration.sum (fin φ.apexPorts.length)))

/-- Order the graph edges by variable and ring position; then by clause, wire gap, spoke, and
cap. The three parallel rails of a join have separate positions. -/
def reductionEdges : OrderedEnumeration φ.ReductionEdge :=
  (φ.usedVariableEnumeration.sigma (fun v => ringEdgeEnumeration (φ.ringSize v))).sum
    (((fin φ.length).prod (fin 3)).sum
      (((fin (φ.apexNetwork.schedule.length + 1)).prod (fin φ.apexPorts.length)).sum
        ((fin φ.apexPorts.length).sum (fin (φ.apexPorts.length / 2)))))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
