/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PipeManiaDefs

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PipeManiaInstance) :
    pipeManiaDec (bitEncode i) = true ↔ WellFormed i ∧ PipeManiaFeasible i := by
  simp [pipeManiaDec, bitDecode_bitEncode]

/-- A `1 × 2` board, source `(0, 0)` pointing right, and the obstacle flag `b` on `(0, 1)`;
one traversal. -/
private abbrev row (b : Bool) : PipeManiaInstance := ([[false, b]], (0, 0, 1), 1)

/-- Without the obstacle the stream traverses `(0, 1)`. -/
private theorem row_feasible : PipeManiaFeasible (row false) := by
  refine ⟨[(0, 1)], rfl, fun x hx => ?_, fun _ => ?_, fun k hk => ?_, fun k hk => ?_,
    fun x hx => ?_, fun k hk j hj h1 _ => ?_⟩
  · simp only [List.mem_singleton] at hx
    subst hx
    simp [IsFree, rows, cols, source]
  · simp [Toward, tile, source, outlet]
  · obtain rfl : k = 0 := by change k < 1 at hk; omega
    exact ⟨1, by decide, by simp [Toward, tile, source]⟩
  · change k < 1 - 1 at hk
    omega
  · simp only [List.mem_singleton] at hx
    subst hx
    simp
  · change k ≤ 1 at hk
    omega

/-- With the obstacle the source's outlet leads into it. -/
private theorem row_not_feasible : ¬ PipeManiaFeasible (row true) := by
  rintro ⟨w, hlen, hfree, hout, -⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
  have hx := hout (by decide)
  obtain ⟨x1, x2⟩ := x
  simp [Toward, tile, source, outlet] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have := (hfree (0, 1) (by simp)).1
  simp [IsFree, rows, cols] at this

/-- The decision problem accepts the open `1 × 2` board with one traversal. -/
example : pipeManiaDec (bitEncode (row false)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed IsFree source outlet rows cols; decide, row_feasible⟩

/-- It rejects the board with an obstacle in front of the source, a well-formed instance. -/
example : WellFormed (row true) ∧ pipeManiaDec (bitEncode (row true)) = false :=
  ⟨by unfold WellFormed IsFree source outlet rows cols; decide, by
    simp [pipeManiaDec, bitDecode_bitEncode, row_not_feasible]⟩

/-- It rejects the outlet `5` with no traversal: the empty route meets every condition, and
only the outlet check rejects it. -/
example : PipeManiaFeasible (([[false]], (0, 0, 5), 0) : PipeManiaInstance) ∧
    pipeManiaDec (bitEncode (([[false]], (0, 0, 5), 0) : PipeManiaInstance)) = false := by
  have hw : ¬ WellFormed (([[false]], (0, 0, 5), 0) : PipeManiaInstance) := by
    unfold WellFormed IsFree source outlet rows cols; decide
  refine ⟨⟨[], rfl, fun x hx => by simp at hx, fun h => absurd h (lt_irrefl 0),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => ?_, fun x hx => by simp at hx,
    fun k hk j hj h1 _ => ?_⟩, by simp [pipeManiaDec, bitDecode_bitEncode, hw]⟩
  · change k < 0 - 1 at hk
    omega
  · change k ≤ 0 at hk
    omega

/-- A lone continuation bit is a truncated instance encoding. -/
example : pipeManiaDec [true] = false := by
  have h : bitDecode (α := PipeManiaInstance) [true] = none := rfl
  simp [pipeManiaDec, h]

end MetaMathlibExt.Complexity.NPComplete.PipeMania
