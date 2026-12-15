/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostReductionData
public import CSLibExt.Computability.Complexity.PolynomialEncoding.EnumerationPositions

/-!
# Arithmetic labels for junction rings

The output graph uses consecutive numeric labels. A ring has `3 * m` vertices and `5 * m`
edges when it has `m` junctions. The arithmetic below uses the enumeration's actual prefix
sizes and the fixed order of rails, junctions and terminal positions, without identifying any
parallel edge numbers.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

/-- Number of junction and terminal positions in a ring of size `m`. -/
@[simp] theorem ringVertexEnumeration_length (m : ℕ) :
    (ringVertexEnumeration m).entries.length = 3 * m := by
  simp only [ringVertexEnumeration, sum_length, prod_length, fin_length, bool_length]
  omega

/-- Number of rail and terminal edges in a ring of size `m`. -/
@[simp] theorem ringEdgeEnumeration_length (m : ℕ) :
    (ringEdgeEnumeration m).entries.length = 5 * m := by
  simp only [ringEdgeEnumeration, sum_length, prod_length, fin_length, bool_length]
  omega

/-- The terminal number local to a ring, after the junctions. -/
@[simp] theorem ringTerminal_numbering {m : ℕ} (i : Fin m) (b : Bool) :
    ((ringVertexEnumeration m).numbering (.inr (i, b))).val = m + 2 * i.val + b.toNat := by
  change (((fin m).sum ((fin m).prod OrderedEnumeration.bool)).numbering (.inr (i, b))).val = _
  rw [sum_numbering_inr, prod_numbering_val, fin_numbering_val, bool_numbering_val,
    fin_length, bool_length]
  omega

/-- The index within the rail block retains the index of each rail in a parallel triple. -/
@[simp] theorem ringRail_numbering {m : ℕ} (i : Fin m) (r : Fin 3) :
    ((ringEdgeEnumeration m).numbering (.inl (i, r))).val = 3 * i.val + r.val := by
  change ((((fin m).prod (fin 3)).sum ((fin m).prod OrderedEnumeration.bool)).numbering
    (.inl (i, r))).val = _
  rw [sum_numbering_inl, prod_numbering_val, fin_numbering_val, fin_numbering_val, fin_length]
  omega

/-- Terminal edges are numbered immediately after the preceding rail block. -/
@[simp] theorem ringTerminalEdge_numbering {m : ℕ} (i : Fin m) (b : Bool) :
    ((ringEdgeEnumeration m).numbering (.inr (i, b))).val = 3 * m + 2 * i.val + b.toNat := by
  change ((((fin m).prod (fin 3)).sum ((fin m).prod OrderedEnumeration.bool)).numbering
    (.inr (i, b))).val = _
  rw [sum_numbering_inr, prod_numbering_val, fin_numbering_val, bool_numbering_val,
    prod_length, fin_length, fin_length, bool_length]
  omega

variable {n : ℕ} (φ : TriangleFormula n)

/-- Total number of ring junction positions strictly preceding the given variable's ring. -/
def ringJunctionOffset (v : φ.UsedVariable) : ℕ :=
  ((φ.usedVariables.take (φ.usedVariableEnumeration.numbering v).val).map φ.ringSize).sum

private theorem sum_scaled {α : Type*} (c : ℕ) (f : α → ℕ) (xs : List α) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- The start of the variable's vertex block in the exact target enumeration. -/
theorem ringVertexOffset_eq (v : φ.UsedVariable) :
    fiberOffset φ.usedVariables (fun u => ringVertexEnumeration (φ.ringSize u)) v =
      3 * φ.ringJunctionOffset v := by
  let xs := φ.usedVariables.take (@List.idxOf _ (@instBEqOfDecidableEq _ _) v φ.usedVariables)
  change (xs.map (fun i => (ringVertexEnumeration (φ.ringSize i)).entries.length)).sum =
    3 * (xs.map φ.ringSize).sum
  simpa only [ringVertexEnumeration_length] using sum_scaled 3 φ.ringSize xs

/-- The start of the variable's edge block in the exact target enumeration. -/
theorem ringEdgeOffset_eq (v : φ.UsedVariable) :
    fiberOffset φ.usedVariables (fun u => ringEdgeEnumeration (φ.ringSize u)) v =
      5 * φ.ringJunctionOffset v := by
  let xs := φ.usedVariables.take (@List.idxOf _ (@instBEqOfDecidableEq _ _) v φ.usedVariables)
  change (xs.map (fun i => (ringEdgeEnumeration (φ.ringSize i)).entries.length)).sum =
    5 * (xs.map φ.ringSize).sum
  simpa only [ringEdgeEnumeration_length] using sum_scaled 5 φ.ringSize xs

/-- The canonical numeric label of a junction. -/
theorem reductionJunction_numbering (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) :
    (φ.reductionVertices.numbering (φ.junctionVertex v i)).val =
      3 * φ.ringJunctionOffset v + i.val := by
  change ((φ.usedVariableEnumeration.sigma (fun u => ringVertexEnumeration (φ.ringSize u))).sum
    _ |>.numbering (.inl ⟨v, .inl i⟩)).val = _
  rw [sum_numbering_inl, sigma_numbering_val]
  change fiberOffset φ.usedVariables _ v + ((ringVertexEnumeration _).numbering (.inl i)).val = _
  rw [φ.ringVertexOffset_eq]
  change 3 * φ.ringJunctionOffset v +
    (((fin _).sum ((fin _).prod OrderedEnumeration.bool)).numbering (.inl i)).val = _
  rw [sum_numbering_inl, fin_numbering_val]

/-- The canonical numeric label of a variable terminal with cyclic slot `2*i + b`. -/
theorem reductionRingTerminal_numbering (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (b : Bool) :
    (φ.reductionVertices.numbering (.inl ⟨v, .inr (i, b)⟩)).val =
      3 * φ.ringJunctionOffset v + φ.ringSize v + 2 * i.val + b.toNat := by
  unfold reductionVertices
  rw [sum_numbering_inl, sigma_numbering_val]
  change fiberOffset φ.usedVariables _ v +
    ((ringVertexEnumeration _).numbering (.inr (i, b))).val = _
  rw [φ.ringVertexOffset_eq, ringTerminal_numbering]
  omega

/-- The canonical numeric label of a rail, keeping its index within the parallel triple. -/
theorem reductionRail_numbering (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (r : Fin 3) :
    (φ.reductionEdges.numbering (φ.ringEdge v (.inl (i, r)))).val =
      5 * φ.ringJunctionOffset v + 3 * i.val + r.val := by
  unfold reductionEdges ringEdge
  rw [sum_numbering_inl, sigma_numbering_val]
  change fiberOffset φ.usedVariables _ v + ((ringEdgeEnumeration _).numbering (.inl (i, r))).val = _
  rw [φ.ringEdgeOffset_eq, ringRail_numbering]
  omega

/-- The canonical numeric label of a terminal edge, at cyclic slot `2*i + b`. -/
theorem reductionRingTerminalEdge_numbering (v : φ.UsedVariable)
    (i : Fin (φ.ringSize v)) (b : Bool) :
    (φ.reductionEdges.numbering (φ.ringEdge v (.inr (i, b)))).val =
      5 * φ.ringJunctionOffset v + 3 * φ.ringSize v + 2 * i.val + b.toNat := by
  unfold reductionEdges ringEdge
  rw [sum_numbering_inl, sigma_numbering_val]
  change fiberOffset φ.usedVariables _ v + ((ringEdgeEnumeration _).numbering (.inr (i, b))).val = _
  rw [φ.ringEdgeOffset_eq, ringTerminalEdge_numbering]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
