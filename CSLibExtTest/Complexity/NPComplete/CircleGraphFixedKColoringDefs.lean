/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CircleGraphFixedKColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (K : ℕ) (i : CircleGraphFixedKColoringInstance) :
    circleGraphFixedKColoringDec K (bitEncode i) = true ↔
      WellFormed i ∧ CircleGraphFixedKColoringFeasible K i := by
  simp [circleGraphFixedKColoringDec, bitDecode_bitEncode]

/-- The chords `(0, 2)` and `(1, 3)` interleave, so they are adjacent. -/
example : (circleGraph [(0, 2), (1, 3)]).Adj 0 1 := by
  simp [circleGraph, SimpleGraph.fromRel_adj]

/-- The nested chords `(0, 3)` and `(1, 2)` do not interleave, so they are not adjacent. -/
example : ¬ (circleGraph [(0, 3), (1, 2)]).Adj 0 1 := by
  simp [circleGraph, SimpleGraph.fromRel_adj]

/-- The disjoint chords `(0, 1)` and `(2, 3)` are not adjacent. -/
example : ¬ (circleGraph [(0, 1), (2, 3)]).Adj 0 1 := by
  simp [circleGraph, SimpleGraph.fromRel_adj]

/-- Two interleaving chords form an edge, which two colors color: accepted for `K = 2`. -/
example : circleGraphFixedKColoringDec 2 (bitEncode [(0, 2), (1, 3)]) = true := by
  have hw : WellFormed [(0, 2), (1, 3)] := by unfold WellFormed; decide
  have hf : CircleGraphFixedKColoringFeasible 2 [(0, 2), (1, 3)] := by
    show (circleGraph _).Colorable 2
    simpa using (circleGraph [(0, 2), (1, 3)]).colorable_of_fintype
  simp [circleGraphFixedKColoringDec, bitDecode_bitEncode, hw, hf]

/-- Two interleaving chords are adjacent, so one color is not enough: the well-formed instance
is rejected for `K = 1`. -/
example : circleGraphFixedKColoringDec 1 (bitEncode [(0, 2), (1, 3)]) = false := by
  have hw : WellFormed [(0, 2), (1, 3)] := by unfold WellFormed; decide
  have hf : ¬ CircleGraphFixedKColoringFeasible 1 [(0, 2), (1, 3)] := by
    rintro ⟨c⟩
    exact c.valid (by simp [circleGraph, SimpleGraph.fromRel_adj] : (circleGraph
      [(0, 2), (1, 3)]).Adj 0 1) (Subsingleton.elim _ _)
  simp [circleGraphFixedKColoringDec, bitDecode_bitEncode, hw, hf]

/-- Nested chords are not adjacent, so one color suffices: accepted for `K = 1`. -/
example : circleGraphFixedKColoringDec 1 (bitEncode [(0, 3), (1, 2)]) = true := by
  have hw : WellFormed [(0, 3), (1, 2)] := by unfold WellFormed; decide
  have hf : CircleGraphFixedKColoringFeasible 1 [(0, 3), (1, 2)] :=
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by
      fin_cases u <;> fin_cases v <;> simp_all [circleGraph, SimpleGraph.fromRel_adj]⟩
  simp [circleGraphFixedKColoringDec, bitDecode_bitEncode, hw, hf]

/-- A chord written with its endpoints in decreasing order is malformed, although its one-vertex
circle graph is 1-colorable. -/
example : CircleGraphFixedKColoringFeasible 1 [(2, 0)] ∧ ¬ WellFormed [(2, 0)] :=
  ⟨⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h =>
      absurd (Subsingleton.elim (α := Fin 1) u v) h.ne⟩,
    by unfold WellFormed; decide⟩

/-- Two chords sharing the endpoint `0` are malformed, although they do not interleave and one
color suffices. -/
example : CircleGraphFixedKColoringFeasible 1 [(0, 1), (0, 2)] ∧ ¬ WellFormed [(0, 1), (0, 2)] :=
  ⟨⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u v} h => by
      fin_cases u <;> fin_cases v <;> simp_all [circleGraph, SimpleGraph.fromRel_adj]⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (K : ℕ) : circleGraphFixedKColoringDec K [true] = false := by
  have h : bitDecode (α := CircleGraphFixedKColoringInstance) [true] = none := rfl
  simp [circleGraphFixedKColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring
