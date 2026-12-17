/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : GraphIsomorphismWithRestrictionsInstance) :
    graphIsomorphismWithRestrictionsDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphIsomorphismWithRestrictionsFeasible i := by
  simp [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode]

/-- Two copies of the single edge `0 - 1`, with `0 ↦ 0` forbidden. -/
private abbrev yes : GraphIsomorphismWithRestrictionsInstance := (2, [(0, 1)], [(0, 1)], [(0, 0)])

/-- Two copies of the single edge `0 - 1`, with both images of `0` forbidden. -/
private abbrev no : GraphIsomorphismWithRestrictionsInstance :=
  (2, [(0, 1)], [(0, 1)], [(0, 0), (0, 1)])

/-- The swap of `0` and `1` is an automorphism of the graph with the single edge `0 - 1`. -/
private def swapIso (R : List (ℕ × ℕ)) :
    Graph₁ (2, [(0, 1)], [(0, 1)], R) ≃g Graph₂ (2, [(0, 1)], [(0, 1)], R) where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> simp [Graph₁, Graph₂, Cslib.Complexity.Karp.edgeGraph]

/-- The instance `yes` is well formed. -/
example : WellFormed yes := by unfold WellFormed; decide

/-- The instance `yes` is feasible: the swap sends `0` to `1`, avoiding the forbidden pair. -/
private theorem yes_feasible : GraphIsomorphismWithRestrictionsFeasible yes :=
  ⟨swapIso _, by decide⟩

/-- The instance `no` is infeasible: every isomorphism sends `0` to `0` or `1`, and both pairs
are forbidden. -/
private theorem no_not_feasible : ¬ GraphIsomorphismWithRestrictionsFeasible no := by
  rintro ⟨π, hπ⟩
  have h := hπ 0
  generalize π 0 = w at h
  fin_cases w <;> simp at h

/-- The restriction does not replace the isomorphism: an edge and the empty graph on two vertices
are not isomorphic, even with nothing forbidden. -/
example : ¬ GraphIsomorphismWithRestrictionsFeasible (2, [(0, 1)], [], []) := by
  rintro ⟨π, -⟩
  have h : (Graph₁ ((2, [(0, 1)], [], []) : GraphIsomorphismWithRestrictionsInstance)).Adj 0 1 := by
    simp [Graph₁, Cslib.Complexity.Karp.edgeGraph]
  have := π.map_rel_iff.2 h
  simp [Graph₂, Cslib.Complexity.Karp.edgeGraph] at this

/-- The decision problem accepts the encoding of `yes`. -/
example : graphIsomorphismWithRestrictionsDec (bitEncode yes) = true := by
  have hw : WellFormed yes := by unfold WellFormed; decide
  simp [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, hw, yes_feasible]

/-- It rejects the encoding of `no`, a well-formed instance with no admissible isomorphism. -/
example : WellFormed no ∧ graphIsomorphismWithRestrictionsDec (bitEncode no) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, no_not_feasible]

/-- It rejects a malformed instance that is feasible: the forbidden pair `(0, 2)` names no vertex,
so the identity avoids it, and only well formedness rejects the instance. -/
example :
    GraphIsomorphismWithRestrictionsFeasible (2, [(0, 1)], [(0, 1)], [(0, 2)]) ∧
      graphIsomorphismWithRestrictionsDec
        (bitEncode ((2, [(0, 1)], [(0, 1)], [(0, 2)]) :
          GraphIsomorphismWithRestrictionsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], [(0, 1)], [(0, 2)]) :
      GraphIsomorphismWithRestrictionsInstance) := by unfold WellFormed; decide
  refine ⟨⟨SimpleGraph.Iso.refl, by decide⟩, ?_⟩
  simp [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, hw]

/-- Malformed: the first edge list has a loop. -/
example : ¬ WellFormed (2, [(0, 0)], [], []) := by unfold WellFormed; decide

/-- Malformed: the second edge list lists an edge in both directions. -/
example : ¬ WellFormed (2, [], [(0, 1), (1, 0)], []) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : graphIsomorphismWithRestrictionsDec [true] = false := by
  have h : bitDecode (α := GraphIsomorphismWithRestrictionsInstance) [true] = none := rfl
  simp [graphIsomorphismWithRestrictionsDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
