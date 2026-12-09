/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphHomomorphismTriangleDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphHomomorphismTriangleInstance) :
    graphHomomorphismTriangleDec (bitEncode i) = true ↔
      GraphHomomorphismIdentification.WellFormed (withTriangle i) ∧
        GraphHomomorphismIdentificationFeasible (withTriangle i) := by
  simp [graphHomomorphismTriangleDec, bitDecode_bitEncode]

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev tri : GraphHomomorphismTriangleInstance := (3, [(0, 1), (1, 2), (0, 2)])

/-- The triangle is its own image under the identity, with singleton fibres. -/
private theorem tri_feasible : GraphHomomorphismIdentificationFeasible (withTriangle tri) := by
  refine ⟨id, Function.surjective_id, fun x u hu v hv huv => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, id] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · ext a b
    simp only [SimpleGraph.map_adj', GraphG, GraphH, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj, id]
    fin_cases a <;> fin_cases b <;> decide

/-- The triangle maps onto the triangle: accepted. -/
example : graphHomomorphismTriangleDec (bitEncode tri) = true := by
  have hw : GraphHomomorphismIdentification.WellFormed (withTriangle tri) := by
    unfold GraphHomomorphismIdentification.WellFormed; decide
  simp [graphHomomorphismTriangleDec, bitDecode_bitEncode, hw, tri_feasible]

/-- The path `0 - 1 - 2` would have to map bijectively onto the triangle, but then the images of
its ends are adjacent in the triangle and in no image edge: well formed but rejected. -/
example :
    GraphHomomorphismIdentification.WellFormed (withTriangle ((3, [(0, 1), (1,
        2)]) : GraphHomomorphismTriangleInstance)) ∧
    graphHomomorphismTriangleDec (bitEncode ((3, [(0, 1), (1,
        2)]) : GraphHomomorphismTriangleInstance)) = false := by
  have h : ¬ GraphHomomorphismIdentificationFeasible
      (withTriangle ((3, [(0, 1), (1, 2)]) : GraphHomomorphismTriangleInstance)) := by
    rintro ⟨f, hs, -, hmap⟩
    have hinj : Function.Injective f := (Finite.injective_iff_surjective).mpr hs
    have hne : f 0 ≠ f 2 := fun e => absurd (hinj e) (by decide)
    have hH : (GraphH (withTriangle ((3, [(0, 1), (1,
        2)]) : GraphHomomorphismTriangleInstance))).Adj (f 0) (f 2) := by
      simp only [GraphH, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      revert hne
      generalize f 0 = a
      generalize f 2 = b
      revert a b
      decide
    rw [← hmap] at hH
    obtain ⟨-, u, v, huv, hu, hv⟩ := hH
    rw [hinj hu, hinj hv] at huv
    simp [GraphG, Cslib.Complexity.Karp.edgeGraph] at huv
  exact ⟨by unfold GraphHomomorphismIdentification.WellFormed; decide,
    by simp [graphHomomorphismTriangleDec, bitDecode_bitEncode, h]⟩

/-- An edge listed in both directions is malformed. -/
example : ¬ GraphHomomorphismIdentification.WellFormed
    (withTriangle ((3, [(0, 1), (1, 0), (1, 2), (0, 2)]) : GraphHomomorphismTriangleInstance)) := by
  unfold GraphHomomorphismIdentification.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphHomomorphismTriangleDec [true] = false := by
  have h : bitDecode (α := GraphHomomorphismTriangleInstance) [true] = none := rfl
  simp [graphHomomorphismTriangleDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismTriangle
