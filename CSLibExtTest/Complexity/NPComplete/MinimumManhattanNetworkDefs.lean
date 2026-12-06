/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumManhattanNetworkInstance) :
    minimumManhattanNetworkDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumManhattanNetworkFeasible i := by
  simp [minimumManhattanNetworkDec, bitDecode_bitEncode]

/-- A single terminal needs no segments: its one-point path has length `0`. -/
private theorem feasible_single (L : ℕ) :
    MinimumManhattanNetworkFeasible (([((0, 0), (0, 0))], L) : MinimumManhattanNetworkInstance) := by
  refine ⟨[], by simp, by simp, fun p hp q hq => ⟨[p], rfl, ?_, ?_, ?_⟩⟩
  · simp only [points, List.map_cons, List.map_nil, List.mem_singleton] at hp hq
    simp [hp, hq]
  · simp [IsRectilinearPathIn]
  · simp only [points, List.map_cons, List.map_nil, List.mem_singleton] at hp hq
    simp [pathLength, l1Dist, hp, hq]

/-- The decision problem accepts a single terminal with the bound `1`. -/
example :
    minimumManhattanNetworkDec
        (bitEncode (([((0, 0), (0, 0))], 1) : MinimumManhattanNetworkInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_single 1⟩

/-- The bound `0` is malformed, although a single terminal meets it. -/
example :
    MinimumManhattanNetworkFeasible (([((0, 0), (0, 0))], 0) : MinimumManhattanNetworkInstance) ∧
      minimumManhattanNetworkDec
        (bitEncode (([((0, 0), (0, 0))], 0) : MinimumManhattanNetworkInstance)) = false := by
  have hw : ¬ WellFormed (([((0, 0), (0, 0))], 0) : MinimumManhattanNetworkInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_single 0, by simp [minimumManhattanNetworkDec, bitDecode_bitEncode, hw]⟩

/-- A coordinate is the difference of its positive and negative parts. -/
example : points (([((3, 1), (0, 2))], 1) : MinimumManhattanNetworkInstance) = [(2, -2)] := by
  norm_num [points]

/-- The `L₁` distance of `(0, 0)` and `(1, -2)` is `3`. -/
example : l1Dist (0, 0) (1, -2) = 3 := by
  norm_num [l1Dist]

/-- The length of a path sums the `L₁` distances of consecutive points. -/
example : pathLength [(0, 0), (1, 0), (1, 2)] = 3 := by
  norm_num [pathLength, l1Dist]

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumManhattanNetworkDec [true] = false := by
  have h : bitDecode (α := MinimumManhattanNetworkInstance) [true] = none := rfl
  simp [minimumManhattanNetworkDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork
