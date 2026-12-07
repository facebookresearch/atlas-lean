/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LongestDirectedPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath

open Cslib.Algorithms.Lean (DirectedAdjacency)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Arcs `A` on two vertices, bound `K`, from `0` to `1`. -/
private abbrev two (A : List (ℕ × ℕ × ℕ)) (K : ℕ) : LongestDirectedPathInstance := (2, A, K, 0, 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : LongestDirectedPathInstance) :
    longestDirectedPathDec (bitEncode i) = true ↔ WellFormed i ∧ LongestDirectedPathFeasible i := by
  simp [longestDirectedPathDec, bitDecode_bitEncode]

/-- `arcLength` reads an arc's length and defaults to `0` off the arcs, including the reverse. -/
example : arcLength (two [(0, 1, 3)] 3) 0 1 = 3 ∧ arcLength (two [(0, 1, 3)] 3) 1 0 = 0 := by
  decide

/-- On two vertices, a repetition-free chain from `0` to `1` is `[0, 1]`. -/
private theorem chain_eq {A : List (ℕ × ℕ × ℕ)} {K : ℕ} {p : List (Fin 2)}
    (h : p.IsChainFromTo (Graph (two A K)).Edge 0 1) (hnd : p.Nodup) : p = [0, 1] := by
  obtain ⟨-, hne, hhead, hlast⟩ := h
  have hlen : p.length ≤ 2 := by simpa using hnd.length_le_card
  match p, hne, hhead, hlast, hlen with
  | [a], _, hh, hl, _ => simp at hh hl; exact absurd (hh.symm.trans hl) (by simp)
  | [a, b], _, hh, hl, _ => simp at hh hl; rw [hh, hl]

/-- The arc `0 → 1` of length `3` is a path of weight `3`. -/
private theorem arc3_feasible : LongestDirectedPathFeasible (two [(0, 1, 3)] 3) := by
  refine ⟨0, 1, rfl, rfl, [0, 1], ⟨?_, by simp, rfl, rfl⟩, by decide, by decide⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  unfold DirectedAdjacency.Edge
  decide

/-- The decision problem accepts the arc with bound `3`. -/
example : longestDirectedPathDec (bitEncode (two [(0, 1, 3)] 3)) = true := by
  have hw : WellFormed (two [(0, 1, 3)] 3) := by unfold WellFormed; decide
  simp [longestDirectedPathDec, bitDecode_bitEncode, hw, arc3_feasible]

/-- The only path from `0` to `1` weighs `3`, below the bound `4`. -/
private theorem arc4_infeasible : ¬ LongestDirectedPathFeasible (two [(0, 1, 3)] 4) := by
  rintro ⟨s, t, hs, ht, p, hp, hnd, hK⟩
  obtain rfl : s = 0 := Fin.ext hs
  obtain rfl : t = 1 := Fin.ext ht
  rw [chain_eq hp hnd] at hK
  exact absurd hK (by decide)

/-- The decision problem rejects the well-formed arc with bound `4`. -/
example : WellFormed (two [(0, 1, 3)] 4) ∧
    longestDirectedPathDec (bitEncode (two [(0, 1, 3)] 4)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestDirectedPathDec, bitDecode_bitEncode, arc4_infeasible]

/-- Arcs are directed: the arc `1 → 0` gives no path from `0` to `1`. -/
private theorem reversed_infeasible : ¬ LongestDirectedPathFeasible (two [(1, 0, 3)] 1) := by
  rintro ⟨s, t, hs, ht, p, hp, hnd, -⟩
  obtain rfl : s = 0 := Fin.ext hs
  obtain rfl : t = 1 := Fin.ext ht
  have hc := hp.isChain
  rw [chain_eq hp hnd] at hc
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  unfold DirectedAdjacency.Edge at hc
  exact absurd hc (by decide)

/-- The decision problem rejects the well-formed reversed arc. -/
example : WellFormed (two [(1, 0, 3)] 1) ∧
    longestDirectedPathDec (bitEncode (two [(1, 0, 3)] 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [longestDirectedPathDec, bitDecode_bitEncode, reversed_infeasible]

/-- A loop beside the arc changes no path, so feasibility alone holds. -/
private theorem loop_feasible : LongestDirectedPathFeasible (two [(0, 1, 3), (1, 1, 1)] 3) := by
  refine ⟨0, 1, rfl, rfl, [0, 1], ⟨?_, by simp, rfl, rfl⟩, by decide, by decide⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  unfold DirectedAdjacency.Edge
  decide

/-- Well-formedness forbids loops, so the decision problem rejects it. -/
example : ¬ WellFormed (two [(0, 1, 3), (1, 1, 1)] 3) ∧
    longestDirectedPathDec (bitEncode (two [(0, 1, 3), (1, 1, 1)] 3)) = false := by
  have hw : ¬ WellFormed (two [(0, 1, 3), (1, 1, 1)] 3) := by unfold WellFormed; decide
  exact ⟨hw, by simp [longestDirectedPathDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an arc of length `0`, the bound `0`, and an end vertex out of range. -/
example : ¬ WellFormed (two [(0, 1, 0)] 1) ∧ ¬ WellFormed (two [(0, 1, 3)] 0) ∧
    ¬ WellFormed ((2, [(0, 1, 3)], 3, 0, 2) : LongestDirectedPathInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : longestDirectedPathDec [true] = false := by
  have h : bitDecode (α := LongestDirectedPathInstance) [true] = none := rfl
  simp [longestDirectedPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.LongestDirectedPath
