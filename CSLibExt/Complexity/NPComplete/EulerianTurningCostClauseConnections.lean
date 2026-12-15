/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTriangles
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostVariablePorts
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.ProdSigma
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraphComponents
import Mathlib.Data.List.Nodup

/-!
# The variable rings and clause connections for a triangle formula

Each occurring variable has a ring with enough terminals for all its clause occurrences. A
clause edge joins the outgoing half-edge port at one corner to the incoming half-edge port at
the next corner. Clause identities are retained, including when two clauses have the same
variable names. The remaining terminals are reserved for the apex connections.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

namespace TriangleFormula

variable {n : ℕ} (φ : TriangleFormula n)

/-- Occurrences are clause indices with a corner index. -/
abbrev Corner := Fin φ.length × Fin 3

/-- The variable and sign at a corner. -/
def literalAt (q : φ.Corner) : Fin n × Bool := (φ.get q.1).literal q.2

/-- All corners, in lexicographic order by clause and by corner. -/
def corners : List φ.Corner := (List.finRange φ.length).product (List.finRange 3)

/-- The corners naming a given variable, in their order of occurrence. -/
def occurrences (v : Fin n) : List φ.Corner :=
  φ.corners.filter fun q => decide ((φ.literalAt q).1 = v)

@[simp]
theorem mem_occurrences (v : Fin n) (q : φ.Corner) :
    q ∈ φ.occurrences v ↔ (φ.literalAt q).1 = v := by
  rcases q with ⟨i, j⟩
  simp [occurrences, corners]

/-- The occurrence list for a variable contains no duplicate corners. -/
theorem occurrences_nodup (v : Fin n) : (φ.occurrences v).Nodup := by
  apply List.Nodup.filter
  exact (List.nodup_finRange _).product (List.nodup_finRange _)

/-- Only variables with an occurrence need a ring in the graph. -/
abbrev UsedVariable := {v : Fin n // ∃ q, q ∈ φ.occurrences v}

/-- The occurring variable at a corner. -/
def variableOf (q : φ.Corner) : φ.UsedVariable :=
  ⟨(φ.literalAt q).1, ⟨q, (φ.mem_occurrences _ _).mpr rfl⟩⟩

/-- The number of occurrences of a used variable. -/
def occurrenceCount (v : φ.UsedVariable) : ℕ := (φ.occurrences v.val).length

/-- Used variables have at least one occurrence. -/
theorem occurrenceCount_pos (v : φ.UsedVariable) : 0 < φ.occurrenceCount v := by
  obtain ⟨q, hq⟩ := v.prop
  exact List.length_pos_of_mem hq

/-- The position of a corner in its variable's occurrence list. -/
def occurrenceIndex (q : φ.Corner) : Fin (φ.occurrenceCount (φ.variableOf q)) :=
  ⟨(φ.occurrences (φ.variableOf q).val).idxOf q,
    List.idxOf_lt_length_of_mem ((φ.mem_occurrences _ _).mpr rfl)⟩

/-- Looking up this occurrence index recovers the original corner. -/
theorem get_occurrenceIndex (q : φ.Corner) :
    (φ.occurrences (φ.variableOf q).val).get (φ.occurrenceIndex q) = q :=
  List.getElem_idxOf (φ.occurrenceIndex q).isLt

/-- The ring for a variable has odd size, leaving two apex slots beyond the occurrence blocks. -/
def ringSize (v : φ.UsedVariable) : ℕ := 2 * φ.occurrenceCount v + 1

/-- Every used variable's ring has at least two junctions and hence no loops. -/
theorem ringSize_ge_two (v : φ.UsedVariable) : 2 ≤ φ.ringSize v := by
  have := φ.occurrenceCount_pos v
  unfold ringSize
  omega

/-- The distinct vertex identities of all the variable rings. -/
abbrev VariableVertex := Σ v : φ.UsedVariable, JunctionRingVertex (φ.ringSize v)

/-- The distinct edge identities of all the variable rings. -/
abbrev VariableEdge := Σ v : φ.UsedVariable, JunctionRingEdge (φ.ringSize v)

/-- The disjoint union of the variable rings, before adding the clause and apex connections. -/
def variableGraph : EdgeIndexedMultigraph φ.VariableVertex φ.VariableEdge :=
  sigmaUnion fun v => junctionRingGraph (φ.ringSize_ge_two v)

/-- A variable's ring has one terminal port for each slot of its original cyclic order. -/
theorem ringSize_slots_eq (v : φ.UsedVariable) :
    4 * φ.occurrenceCount v + 2 = 2 * φ.ringSize v := by
  unfold ringSize
  omega

/-- The terminal vertex of one of the two clause half-edges at a corner. The side is numbered
zero for the incoming clause edge and one for the outgoing clause edge. -/
def cornerPort (q : φ.Corner) (side : Fin 2) : φ.VariableVertex :=
  let v := φ.variableOf q
  let i := φ.occurrenceIndex q
  let p := occurrencePort i (φ.literalAt q).2 side
  ⟨v, .inr (junctionRingPort (φ.ringSize v) (p.cast (φ.ringSize_slots_eq v)))⟩

/-- The clause edges join successive corner ports; each triangle has three distinct variables, so
no clause edge has both endpoints on the same ring. -/
def clauseConnections : EdgeIndexedMultigraph φ.VariableVertex φ.Corner where
  ends q := s(φ.cornerPort q 1, φ.cornerPort (q.1, junctionRingNext q.2) 0)
  loopless q v h := by
    have hports : φ.cornerPort q 1 = φ.cornerPort (q.1, junctionRingNext q.2) 0 := by
      rcases Sym2.eq_iff.mp h with he | he <;> exact he.1.trans he.2.symm
    have hvars := congrArg (fun p : φ.VariableVertex => p.1.val) hports
    change ((φ.get q.1).literal q.2).1 = ((φ.get q.1).literal (junctionRingNext q.2)).1 at hvars
    exact junctionRingNext_ne_self (by decide : 2 ≤ 3) q.2
      ((φ.get q.1).distinct hvars).symm

end TriangleFormula

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation
