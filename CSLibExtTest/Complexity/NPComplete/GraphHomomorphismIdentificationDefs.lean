/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphHomomorphismIdentificationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphHomomorphismIdentificationInstance) :
    graphHomomorphismIdentificationDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphHomomorphismIdentificationFeasible i := by
  simp [graphHomomorphismIdentificationDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` folded onto the edge `0 - 1`. -/
private abbrev fold : GraphHomomorphismIdentificationInstance := (3, [(0, 1), (1, 2)], 2, [(0, 1)])

/-- Sending each vertex of the path to its parity folds it onto the edge: onto, with
independent fibres `{0, 2}` and `{1}`, and image the edge. -/
private theorem fold_feasible : GraphHomomorphismIdentificationFeasible fold := by
  refine ⟨fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun b => ?_, fun x => ?_, ?_⟩
  · fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro u hu v hv huv
    simp only [Set.mem_ofPred_eq] at hu hv
    simp only [GraphG, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> fin_cases x <;> simp_all
  · ext a b
    simp only [SimpleGraph.map_adj', GraphG, GraphH, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- The path folds onto the edge: accepted. -/
example : graphHomomorphismIdentificationDec (bitEncode fold) = true := by
  have hw : WellFormed fold := by unfold WellFormed; decide
  simp [graphHomomorphismIdentificationDec, bitDecode_bitEncode, hw, fold_feasible]

/-- Fibres must be independent: the edge collapses onto a single vertex only by putting both
endpoints in one fibre, which is not independent. The image would be right, so the instance is
well formed but rejected. -/
example : WellFormed ((2, [(0, 1)], 1, []) : GraphHomomorphismIdentificationInstance) ∧
    graphHomomorphismIdentificationDec
      (bitEncode ((2, [(0, 1)], 1, []) : GraphHomomorphismIdentificationInstance)) = false := by
  have h : ¬ GraphHomomorphismIdentificationFeasible ((2, [(0, 1)], 1,
      []) : GraphHomomorphismIdentificationInstance) := by
    rintro ⟨f, -, hind, -⟩
    exact hind (f 0) (show f 0 = f 0 from rfl) (show f 1 = f 0 from Subsingleton.elim _ _)
      (by decide) (by simp [GraphG, Cslib.Complexity.Karp.edgeGraph])
  exact ⟨by unfold WellFormed; decide,
    by simp [graphHomomorphismIdentificationDec, bitDecode_bitEncode, h]⟩

/-- The map must be onto: one vertex cannot cover two, although its image has the right (empty)
edge set and its fibres are independent. -/
example :
    ¬ GraphHomomorphismIdentificationFeasible ((1, [], 2,
        []) : GraphHomomorphismIdentificationInstance) := by
  rintro ⟨f, hs, -, -⟩
  obtain ⟨a, ha⟩ := hs 1
  obtain ⟨b, hb⟩ := hs 0
  rw [Subsingleton.elim a b, hb] at ha
  exact absurd ha (by decide)

/-- The image must be all of `H`: the path cannot fold onto two isolated vertices, since its
edges survive in the image. -/
example :
    ¬ GraphHomomorphismIdentificationFeasible ((3, [(0, 1), (1, 2)], 2,
        []) : GraphHomomorphismIdentificationInstance) := by
  rintro ⟨f, -, hind, hmap⟩
  have hne : f 0 ≠ f 1 := fun e => hind (f 0) (show f 0 = f 0 from rfl) (show f 1 = f 0 from e.symm)
    (by decide) (by simp [GraphG, Cslib.Complexity.Karp.edgeGraph])
  have hadj : ((GraphG ((3, [(0, 1), (1, 2)], 2,
      []) : GraphHomomorphismIdentificationInstance)).map f).Adj (f 0) (f 1) :=
    ⟨hne, 0, 1, by simp [GraphG, Cslib.Complexity.Karp.edgeGraph], rfl, rfl⟩
  rw [hmap] at hadj
  simp [GraphH, Cslib.Complexity.Karp.edgeGraph] at hadj

/-- An edge of `H` listed in both directions is malformed. -/
example :
    ¬ WellFormed ((3, [(0, 1), (1, 2)], 2, [(0, 1), (1,
        0)]) : GraphHomomorphismIdentificationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphHomomorphismIdentificationDec [true] = false := by
  have h : bitDecode (α := GraphHomomorphismIdentificationInstance) [true] = none := rfl
  simp [graphHomomorphismIdentificationDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphHomomorphismIdentification
