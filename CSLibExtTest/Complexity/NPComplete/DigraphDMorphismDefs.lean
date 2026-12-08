/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DigraphDMorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DigraphDMorphismInstance) :
    digraphDMorphismDec (bitEncode i) = true ↔ WellFormed i ∧ DigraphDMorphismFeasible i := by
  simp [digraphDMorphismDec, bitDecode_bitEncode]

/-- A digraph maps to itself by the identity. -/
private theorem self_feasible (n : ℕ) (A : List (ℕ × ℕ)) :
    DigraphDMorphismFeasible ((n, A, n, A) : DigraphDMorphismInstance) :=
  ⟨fun u => u, fun _ _ h => Or.inl h, fun _ v' h => ⟨v', rfl, h⟩⟩

/-- The decision problem accepts the single arc mapped to itself. -/
example : digraphDMorphismDec (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) :
    DigraphDMorphismInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : DigraphDMorphismInstance) := by
    unfold WellFormed; decide
  simp [digraphDMorphismDec, bitDecode_bitEncode, hw, self_feasible]

/-- Arcs must land on arcs: a digraph without arcs receives no arc. -/
private theorem no_target_infeasible :
    ¬ DigraphDMorphismFeasible ((2, [(0, 1)], 2, []) : DigraphDMorphismInstance) := by
  rintro ⟨f, h₁, -⟩
  have := h₁ 0 1 (show ((0 : ℕ), (1 : ℕ)) ∈ [(0, 1)] by simp)
  change _ ∈ ([] : List (ℕ × ℕ)) ∨ _ ∈ ([] : List (ℕ × ℕ)) at this
  simp at this

/-- The decision problem rejects the well-formed arc into a digraph without arcs. -/
example : WellFormed ((2, [(0, 1)], 2, []) : DigraphDMorphismInstance) ∧
    digraphDMorphismDec (bitEncode ((2, [(0, 1)], 2, []) : DigraphDMorphismInstance)) =
      false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [digraphDMorphismDec, bitDecode_bitEncode, no_target_infeasible]

/-- The second condition lifts every arc out of an image vertex: the arcless digraph has no map
onto the two-cycle, although the first condition holds vacuously. -/
private theorem lift_infeasible :
    ¬ DigraphDMorphismFeasible ((2, [], 2, [(0, 1), (1, 0)]) : DigraphDMorphismInstance) := by
  rintro ⟨f, -, h₂⟩
  have out : ∀ a : Fin 2, ∃ b : Fin 2, ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 0)] := by decide
  obtain ⟨b, hb⟩ := out (f 0)
  obtain ⟨v, -, hv⟩ := h₂ 0 b hb
  change _ ∈ ([] : List (ℕ × ℕ)) at hv
  simp at hv

/-- The decision problem rejects the well-formed arcless digraph against the two-cycle. -/
example : WellFormed ((2, [], 2, [(0, 1), (1, 0)]) : DigraphDMorphismInstance) ∧
    digraphDMorphismDec (bitEncode ((2, [], 2, [(0, 1), (1, 0)]) :
      DigraphDMorphismInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [digraphDMorphismDec, bitDecode_bitEncode, lift_infeasible]

/-- Repeated arcs are allowed: well-formedness checks only endpoints and loops. -/
example : WellFormed ((2, [(0, 1), (0, 1)], 2, [(0, 1)]) : DigraphDMorphismInstance) := by
  unfold WellFormed; decide

/-- A loop maps to a loop, but well-formedness forbids loops. -/
example : DigraphDMorphismFeasible ((1, [(0, 0)], 1, [(0, 0)]) : DigraphDMorphismInstance) ∧
    ¬ WellFormed ((1, [(0, 0)], 1, [(0, 0)]) : DigraphDMorphismInstance) :=
  ⟨self_feasible _ _, by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : digraphDMorphismDec [true] = false := by
  have h : bitDecode (α := DigraphDMorphismInstance) [true] = none := rfl
  simp [digraphDMorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism
