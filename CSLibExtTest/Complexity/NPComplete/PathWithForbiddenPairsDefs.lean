/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathWithForbiddenPairsDefs

namespace MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathWithForbiddenPairsInstance) :
    pathWithForbiddenPairsDec (bitEncode i) = true ↔
      WellFormed i ∧ PathWithForbiddenPairsFeasible i := by
  simp [pathWithForbiddenPairsDec, bitDecode_bitEncode]

/-- The path `0 → 1 → 2` with forbidden pairs `C`. -/
private abbrev p3 (C : List (ℕ × ℕ)) : PathWithForbiddenPairsInstance :=
  (3, [(0, 1), (1, 2)], 0, 2, C)

/-- The path `0, 1, 2` follows the arcs and meets every pair whose two ends are equal. -/
private theorem p3_feasible (C : List (ℕ × ℕ))
    (hC : ∀ c ∈ C, c.1 ∈ [0, 1, 2] → c.2 ∈ [0, 1, 2] → c.1 = c.2) :
    PathWithForbiddenPairsFeasible (p3 C) :=
  ⟨[0, 1, 2], rfl, rfl, by simp, by decide, hC⟩

/-- Every path from `0` to `2` contains both ends, so the pair `(0, 2)` cannot be avoided. -/
private theorem p3_not_feasible :
    ¬ PathWithForbiddenPairsFeasible (p3 [(0, 2)]) := by
  rintro ⟨p, hs, ht, -, -, hc⟩
  have h0 : 0 ∈ p := List.mem_of_mem_head? hs
  have h2 : 2 ∈ p := List.mem_of_mem_getLast? ht
  exact absurd (hc (0, 2) (by simp) h0 h2) (by decide)

/-- With no forbidden pair, the path `0, 1, 2` is accepted. -/
example : pathWithForbiddenPairsDec (bitEncode (p3 [])) = true := by
  have hw : WellFormed (p3 []) := by unfold WellFormed; decide
  simp [pathWithForbiddenPairsDec, bitDecode_bitEncode, hw, p3_feasible [] (by simp)]

/-- Forbidding the pair `(0, 2)` of the two ends rejects the well-formed instance. -/
example : WellFormed (p3 [(0, 2)]) ∧ pathWithForbiddenPairsDec (bitEncode (p3 [(0, 2)])) = false :=
  ⟨by unfold WellFormed; decide, by simp [pathWithForbiddenPairsDec, bitDecode_bitEncode,
      p3_not_feasible]⟩

/-- A pair with equal ends forbids nothing. -/
example : PathWithForbiddenPairsFeasible (p3 [(1, 1)]) := p3_feasible _ (by simp)

/-- A path may avoid a forbidden pair by a detour: of `0 → 1 → 3` and `0 → 2 → 3`, the second
avoids the pair `(1, 3)`. -/
example : PathWithForbiddenPairsFeasible ((4, [(0, 1), (1, 3), (0, 2), (2, 3)], 0, 3, [(1, 3)]) :
    PathWithForbiddenPairsInstance) :=
  ⟨[0, 2, 3], rfl, rfl, by simp, by decide, by decide⟩

/-- Arc endpoints must be vertices: the arc `0 → 5` on one vertex is malformed, although the
one-vertex path from `0` to `0` is feasible. -/
example :
    PathWithForbiddenPairsFeasible ((1, [(0, 5)], 0, 0, []) : PathWithForbiddenPairsInstance) ∧
    ¬ WellFormed ((1, [(0, 5)], 0, 0, []) : PathWithForbiddenPairsInstance) :=
  ⟨⟨[0], rfl, rfl, by simp, by decide, by simp⟩, by unfold WellFormed; decide⟩

/-- Pair ends must be vertices. -/
example : ¬ WellFormed (p3 [(0, 7)]) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathWithForbiddenPairsDec [true] = false := by
  have h : bitDecode (α := PathWithForbiddenPairsInstance) [true] = none := rfl
  simp [pathWithForbiddenPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathWithForbiddenPairs
