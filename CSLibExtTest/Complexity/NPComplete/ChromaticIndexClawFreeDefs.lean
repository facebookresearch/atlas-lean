/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticIndexClawFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeColoringInstance) :
    chromaticIndexClawFreeDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeColoringFeasible i := by
  simp [chromaticIndexClawFreeDec, bitDecode_bitEncode]

/-- A graph on at most three vertices has no claw, which needs four distinct vertices. -/
private theorem isClawFree_of_three (E : List (ℕ × ℕ)) :
    (Cslib.Complexity.Karp.edgeGraph 3 E).IsClawFree := by
  rintro ⟨c, l₁, l₂, l₃, h₁, h₂, h₃, h₄, h₅, h₆, -⟩
  fin_cases c <;> fin_cases l₁ <;> fin_cases l₂ <;> fin_cases l₃ <;> simp_all

/-- Two edges at distinct positions that share an endpoint need distinct colors. -/
private theorem path_infeasible : ¬ EdgeColoringFeasible (3, [(0, 1), (1, 2)], 1) := by
  rintro ⟨c, hlen, hlt, hconf⟩
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hlen
  have hx := hlt x (by simp)
  have hy := hlt y (by simp)
  dsimp only at hx hy
  exact hconf 0 (by decide) 1 (by decide) (by decide) (by decide) (by simp; omega)

/-- The path `0 - 1 - 2` needs two colors and is accepted with two. -/
example : chromaticIndexClawFreeDec
    (bitEncode ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 2) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, isClawFree_of_three _, by decide⟩
  have hf : EdgeColoringFeasible (3, [(0, 1), (1, 2)], 2) := ⟨[0, 1], rfl, by decide, by decide⟩
  simp [chromaticIndexClawFreeDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` is a well-formed claw-free instance, but its two edges meet at `1`, so
one color is not enough: the decision problem rejects it. -/
example : chromaticIndexClawFreeDec
    (bitEncode ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) = false := by
  have hw : WellFormed ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, isClawFree_of_three _, by decide⟩
  simp [chromaticIndexClawFreeDec, bitDecode_bitEncode, hw, path_infeasible]

/-- The claw `K_{1,3}` has a 3-edge-coloring, but it is a claw: the claw-free clause rejects
it. -/
example : EdgeColoringFeasible (4, [(0, 1), (0, 2), (0, 3)], 3) ∧
    chromaticIndexClawFreeDec
      (bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance)) = false := by
  have hw : ¬ WellFormed ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeColoringInstance) := by
    rintro ⟨-, h, -⟩
    apply h
    refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    simp [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨⟨[0, 1, 2], rfl, by decide, by decide⟩,
    by simp [chromaticIndexClawFreeDec, bitDecode_bitEncode, hw]⟩

/-- The empty instance with `K = 0` is feasible, but the instance must have `0 < K`. -/
example : EdgeColoringFeasible (0, [], 0) ∧ ¬ WellFormed ((0, [], 0) : EdgeColoringInstance) :=
  ⟨⟨[], rfl, by simp, by simp⟩, fun h => absurd h.2.2 (by decide)⟩

/-- A repeated edge is malformed for the underlying EDGE COLORING instance. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : EdgeColoringInstance) := fun h =>
  absurd h.1 (by unfold EdgeColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticIndexClawFreeDec [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [chromaticIndexClawFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree
