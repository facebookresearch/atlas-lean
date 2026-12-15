/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingNumbering
import Mathlib.Tactic.FinCases

/-!
# Exact local edge numbers for cost rows

A ring junction has incoming rail, outgoing rail and terminal blocks. A fixed port selects
one of these blocks and adds at most two. Incoming rail numbers reverse their cyclic port
order, but the global edge numbers keep each parallel identity. The cost predicate tests
cyclic adjacency independently of the numeric sort orientation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

/-- The base of each of the three two- or three-edge groups at a ring junction. -/
def costPortBases (offset m i prev : ℕ) : Fin 3 → ℕ :=
  ![offset + 3 * prev, offset + 3 * i, offset + 3 * m + 2 * i]

/-- A port's group and fixed increment within that group. -/
def costPortCode (p : Fin 8) : Fin 3 × ℕ :=
  match p.val with
  | 0 => (2, 0)
  | 1 => (0, 2)
  | 2 => (0, 1)
  | 3 => (0, 0)
  | 4 => (2, 1)
  | 5 => (1, 0)
  | 6 => (1, 1)
  | _ => (1, 2)

/-- The exact numeric label of a port's edge, given the three precomputed bases. -/
def costPortLabel (bases : Fin 3 → ℕ) (p : Fin 8) : ℕ :=
  bases (costPortCode p).1 + (costPortCode p).2

/-- Distinct nonadjacent ports are the only candidates with unit cost. -/
abbrev CostPairEligible (p q : Fin 8) : Prop := p ≠ q ∧ ¬(q = p + 1 ∨ q = p - 1)

/-- A canonical cost row is present only once, in increasing edge order. -/
def localCostRow (vertex : ℕ) (bases : Fin 3 → ℕ) (p q : Fin 8) :
    Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let a := costPortLabel bases p
  let b := costPortLabel bases q
  if CostPairEligible p q ∧ a ≤ b then some (vertex, a, b, 1, 1) else none

/-- The list visits all ordered port pairs in the reference graph's port-major order. -/
def localCostRows (vertex : ℕ) (bases : Fin 3 → ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((List.finRange 8).product (List.finRange 8)).filterMap (fun pq =>
    localCostRow vertex bases pq.1 pq.2)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph Machine

variable {n : ℕ} (φ : TriangleFormula n)

/-- The three arithmetic bases for this numbered junction. -/
def numberedCostPortBases (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) : Fin 3 → ℕ :=
  costPortBases (5 * φ.ringJunctionOffset v) (φ.ringSize v) i.val (junctionRingPrev i).val

/-- Arithmetic edge numbers agree exactly with the graph's indexed local port edges. -/
theorem reductionRingPort_numbering (v : φ.UsedVariable) (i : Fin (φ.ringSize v)) (p : Fin 8) :
    (φ.reductionEdges.numbering (φ.ringEdge v (junctionRingPortEdge i p))).val =
      costPortLabel (φ.numberedCostPortBases v i) p := by
  fin_cases p <;>
    simp [junctionRingPortEdge, φ.reductionRail_numbering, φ.reductionRingTerminalEdge_numbering,
      costPortCode, costPortLabel, costPortBases, numberedCostPortBases, Nat.add_assoc]

/-- Unit sparse cost at a numbered candidate is exactly the distinct nonadjacent-port test. -/
theorem sparseReductionCosts_ports_eq_one (v : φ.UsedVariable) (i : Fin (φ.ringSize v))
    (p q : Fin 8) :
    φ.sparseReductionCosts (φ.junctionVertex v i)
      s(φ.ringEdge v (junctionRingPortEdge i p), φ.ringEdge v (junctionRingPortEdge i q)) = 1 ↔
        CostPairEligible p q := by
  let a := φ.ringEdge v (junctionRingPortEdge i p)
  let b := φ.ringEdge v (junctionRingPortEdge i q)
  have ha : φ.reductionGraph.Inc (φ.junctionVertex v i) a := (φ.junctionPorts v i p).prop
  have hb : φ.reductionGraph.Inc (φ.junctionVertex v i) b := (φ.junctionPorts v i q).prop
  have hinj := (junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i).injective
  have he : φ.relevantTurn (φ.junctionVertex v i) a b ↔ p ≠ q := by
    rw [φ.relevantTurn_iff]
    simp only [ha, hb, and_true]
    exact not_congr ⟨fun h => hinj (φ.ringEdge_injective v h), fun h => congrArg
      (fun t => φ.ringEdge v (junctionRingPortEdge i t)) h⟩
  have hc : φ.reductionCosts (φ.junctionVertex v i) s(a, b) =
      junctionRingCosts (.inl i) s(junctionRingPortEdge i p, junctionRingPortEdge i q) := by
    simp [a, b, junctionVertex, ringEdge, reductionCosts, localVariableEdge]
  rw [φ.sparseReductionCosts_mk]
  by_cases h : p = q
  · subst q
    rw [ite_eq_right (fun hh => he.mp hh rfl)]
    simp
  · rw [ite_eq_left (he.mpr h), hc]
    have hp := junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i p
    have hq := junctionRingPortNumber_leftInverse (φ.ringSize_ge_two v) i q
    simp only [junctionRingCosts, Sym2.lift_mk, hp, hq]
    by_cases hn : q = p + 1 ∨ q = p - 1 <;> simp [CostPairEligible, h, hn]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
