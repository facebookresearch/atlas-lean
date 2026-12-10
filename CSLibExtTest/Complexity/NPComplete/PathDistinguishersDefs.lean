/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathDistinguishersDefs

namespace MetaMathlibExt.Complexity.NPComplete.PathDistinguishers

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PathDistinguishersInstance) :
    pathDistinguishersDec (bitEncode i) = true ↔ WellFormed i ∧ PathDistinguishersFeasible i := by
  simp [pathDistinguishersDec, bitDecode_bitEncode]

/-- The single arc `0 → 1`, from `s = 0` to `t = 1`, with `K = 1`. -/
private abbrev arc : PathDistinguishersInstance := (2, [(0, 1)], 0, 1, 1)

/-- The only path from `0` to `1` is `0 → 1`. -/
private theorem isPath_arc {p : List (Fin 2)} (h : IsPath (Graph arc) 0 1 p) : p = [0, 1] := by
  obtain ⟨hh, hl, hn, -⟩ := h
  have hlen := hn.length_le_card
  simp only [Fintype.card_fin] at hlen
  match p, hlen with
  | [], _ => simp at hh
  | [a], _ =>
    simp only [List.map_cons, List.map_nil, List.head?_cons, Option.some.injEq,
      List.getLast?_singleton] at hh hl
    omega
  | [a, b], _ =>
    simp only [List.map_cons, List.map_nil, List.head?_cons, Option.some.injEq,
      List.getLast?_cons_cons, List.getLast?_singleton] at hh hl
    rw [show a = 0 from Fin.ext hh, show b = 1 from Fin.ext hl]
  | _ :: _ :: _ :: _, h => simp at h

/-- `pathArcs` lists the consecutive pairs of a vertex sequence. -/
example : pathArcs ([0, 1, 2] : List (Fin 3)) = [(0, 1), (1, 2)] := rfl

/-- With one `s`-`t` path, the empty set of arcs distinguishes all paths. -/
example : pathDistinguishersDec (bitEncode arc) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, fun v h => ?_, by decide⟩, ∅, by simp, by simp,
    fun p q hp hq => ?_⟩
  · have : ∀ a b, Relation.TransGen (Graph arc).Adj a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
      intro a b h
      induction h with
      | single h => simpa [Graph] using h
      | tail _ h ih => simp [Graph] at h; omega
    have := this v v h
    omega
  · simp [isPath_arc hp, isPath_arc hq]

/-- The cycle `0 → 1 → 0` is malformed: the digraph must be acyclic. -/
example :
    pathDistinguishersDec (bitEncode ((2, [(0, 1), (1, 0)], 0, 1, 1) : PathDistinguishersInstance)) =
      false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0, 1, 1) : PathDistinguishersInstance) :=
    fun h => h.2.1 0 (.tail (b := 1) (.single (by simp [Graph])) (by simp [Graph]))
  simp [pathDistinguishersDec, bitDecode_bitEncode, hw]

/-- A bound above the number of arcs is malformed. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, 1, 2) : PathDistinguishersInstance) :=
  fun h => absurd h.2.2.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : pathDistinguishersDec [true] = false := by
  have h : bitDecode (α := PathDistinguishersInstance) [true] = none := rfl
  simp [pathDistinguishersDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathDistinguishers
