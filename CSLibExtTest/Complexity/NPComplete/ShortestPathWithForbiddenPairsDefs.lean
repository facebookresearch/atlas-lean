/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairsDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ShortestPathWithForbiddenPairsInstance) :
    shortestPathWithForbiddenPairsDec (bitEncode i) = true ↔ WellFormed i ∧ ShortestPathWithForbiddenPairsFeasible i := by
  simp [shortestPathWithForbiddenPairsDec, bitDecode_bitEncode]

/-- The edge `0 - 1` is a path of one edge from `s = 0` to `f = 1`. -/
example :
    shortestPathWithForbiddenPairsDec (bitEncode
      ((2, [(0, 1)], [], 0, 1, 1) : ShortestPathWithForbiddenPairsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [0, 1], rfl, rfl, by simp, by simp, by simp,
    by simp⟩

/-- Forbidding the pair `{0, 1}` rules out every path from `0` to `1`. -/
example :
    WellFormed ((2, [(0, 1)], [(0, 1)], 0, 1, 1) : ShortestPathWithForbiddenPairsInstance) ∧
      shortestPathWithForbiddenPairsDec (bitEncode
        ((2, [(0, 1)], [(0, 1)], 0, 1, 1) : ShortestPathWithForbiddenPairsInstance)) = false := by
  have hf : ¬ ShortestPathWithForbiddenPairsFeasible
      ((2, [(0, 1)], [(0, 1)], 0, 1, 1) : ShortestPathWithForbiddenPairsInstance) := by
    rintro ⟨p, hh, hl, -, -, hc, -⟩
    have h0 : (0 : ℕ) ∈ p := List.mem_of_mem_head? hh
    have h1 : (1 : ℕ) ∈ p := List.mem_of_mem_getLast? hl
    exact absurd (hc (0, 1) (List.mem_singleton_self _) h0 h1) (by decide)
  exact ⟨by unfold WellFormed; decide,
    by simp [shortestPathWithForbiddenPairsDec, bitDecode_bitEncode, hf]⟩

/-- The bound `0` is malformed, although the one-vertex path from `0` to itself meets it. -/
example :
    ShortestPathWithForbiddenPairsFeasible
        ((1, [], [], 0, 0, 0) : ShortestPathWithForbiddenPairsInstance) ∧
      shortestPathWithForbiddenPairsDec (bitEncode
        ((1, [], [], 0, 0, 0) : ShortestPathWithForbiddenPairsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], [], 0, 0, 0) : ShortestPathWithForbiddenPairsInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0], rfl, rfl, by simp, by simp, by simp, by simp⟩,
    by simp [shortestPathWithForbiddenPairsDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : shortestPathWithForbiddenPairsDec [true] = false := by
  have h : bitDecode (α := ShortestPathWithForbiddenPairsInstance) [true] = none := rfl
  simp [shortestPathWithForbiddenPairsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShortestPathWithForbiddenPairs
