/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingRows
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListMachine

/-!
# The variable-ring prefix of the exact numbered graph

The size-driven traversal advances its running vertex number by `3*m` after a ring of size `m`.
This is the same prefix sum that the graph's dependent ordered enumeration uses. Therefore the
complete generated edge prefix agrees with the canonical graph, not just its cardinality.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.OrderedEnumeration

variable {n : ℕ} (φ : TriangleFormula n)

/-- The numeric edge prefix that belongs to the variable rings. -/
def variableRingRows : List (ℕ × ℕ) := φ.usedVariables.flatMap fun v =>
  (ringEdgeEnumeration (φ.ringSize v)).entries.map (fun e => φ.printedEdge (φ.ringEdge v e))

-- A variable after an exact prefix has that prefix's junction count as its offset.
theorem ringOffset_append (pre rest : List φ.UsedVariable) (v : φ.UsedVariable)
    (h : φ.usedVariables = pre ++ v :: rest) :
    φ.ringJunctionOffset v = (pre.map φ.ringSize).sum := by
  have hn := φ.usedVariables_nodup
  rw [h, List.nodup_append] at hn
  have hm : v ∉ pre := fun he => hn.2.2 v he v (by simp) rfl
  let : BEq φ.UsedVariable := @instBEqOfDecidableEq φ.UsedVariable _
  have hp : φ.usedVariables.idxOf v = pre.length := by
    rw [h, List.idxOf_append_of_notMem hm, List.idxOf_cons_self, Nat.add_zero]
  change ((φ.usedVariables.take (φ.usedVariables.idxOf v)).map φ.ringSize).sum = _
  have ht (xs ys : List φ.UsedVariable) : (xs ++ ys).take xs.length = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hp, h, ht]

private theorem ringRows_suffix (pre rest : List φ.UsedVariable)
    (h : φ.usedVariables = pre ++ rest) :
    Machine.allRingRows (3 * (pre.map φ.ringSize).sum) (rest.map φ.ringSize) =
      rest.flatMap fun v =>
        (ringEdgeEnumeration (φ.ringSize v)).entries.map
          (fun e => φ.printedEdge (φ.ringEdge v e)) := by
  induction rest generalizing pre with
  | nil => rfl
  | cons v vs ih =>
    have hPrefix : φ.usedVariables = (pre ++ [v]) ++ vs := by
      simpa only [List.append_assoc, List.singleton_append] using h
    have hOff := φ.ringOffset_append pre vs v h
    have h' := ih (pre ++ [v]) hPrefix
    have hShift : 3 * ((pre ++ [v]).map φ.ringSize).sum =
        3 * (pre.map φ.ringSize).sum + 3 * φ.ringSize v := by
      simp [List.map_append, List.sum_append, Nat.mul_add]
    rw [hShift] at h'
    change Machine.ringRows (3 * (pre.map φ.ringSize).sum) (φ.ringSize v) ++
      Machine.allRingRows (3 * (pre.map φ.ringSize).sum + 3 * φ.ringSize v) (vs.map φ.ringSize) = _
    rw [List.flatMap_cons, φ.printedRingRows_eq, hOff, h']

/-- The actual ring-list machine's specification agrees with the exact numbered ring prefix. -/
theorem allRingRows_eq_variableRingRows :
    Machine.allRingRows 0 (φ.usedVariables.map φ.ringSize) = φ.variableRingRows := by
  have h := φ.ringRows_suffix [] φ.usedVariables rfl
  simpa only [List.map_nil, List.sum_nil, Nat.mul_zero, variableRingRows] using h

/-- The part of the canonical edge order following the variable rings. -/
def remainderEdgeRows : List (ℕ × ℕ) :=
  (((fin φ.length).prod (fin 3)).sum
    (((fin (φ.apexNetwork.schedule.length + 1)).prod (fin φ.apexPorts.length)).sum
      ((fin φ.apexPorts.length).sum (fin (φ.apexPorts.length / 2))))).entries.map
        (fun e => φ.printedEdge (.inr e))

/-- The variable-ring output is the initial block of the complete edge list. -/
theorem edgeRows_eq_ring_append :
    φ.numberedReduction.edgeRows = φ.variableRingRows ++ φ.remainderEdgeRows := by
  rw [φ.numberedReduction_edgeRows_eq_map]
  unfold reductionEdges
  rw [show (∀ {α β : Type} (A : OrderedEnumeration α) (B : OrderedEnumeration β),
    (A.sum B).entries = A.entries.map Sum.inl ++ B.entries.map Sum.inr) from fun _ _ => rfl]
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  unfold variableRingRows usedVariableEnumeration
  change ((φ.usedVariables.flatMap (fun v => (ringEdgeEnumeration (φ.ringSize v)).entries.map
    (Sigma.mk v))).map (φ.printedEdge ∘ Sum.inl)) = _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro v _
  rw [List.map_map]
  rfl

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
