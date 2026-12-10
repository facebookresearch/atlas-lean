/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NurimeizuDefs

namespace MetaMathlibExt.Complexity.NPComplete.Nurimeizu

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NurimeizuInstance) :
    nurimeizuDec (bitEncode i) = true ↔ WellFormed i ∧ NurimeizuFeasible i := by
  simp [nurimeizuDec, bitDecode_bitEncode]

/-- In a grid of one row, two cells are adjacent exactly when their columns differ by one. -/
private theorem adj_row {i : NurimeizuInstance} (hr : rows i = 1) (a b : Cell i) :
    (gridGraph i).Adj a b ↔ ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2) := by
  have := a.1.isLt
  have := b.1.isLt
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
  omega

/-- A connected graph on at most two vertices is a tree: a cycle needs three vertices. -/
private theorem isTree_of_card {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Connected)
    (h2 : Fintype.card V ≤ 2) : G.IsTree := by
  refine ⟨hc, fun v c hcyc => ?_⟩
  have h3 := hcyc.three_le_length
  have hlen := hcyc.support_nodup.length_le_card
  simp at hlen
  omega

/-- A walk in a one-row grid that starts left of column `c` and ends right of it passes
through column `c`. -/
private theorem walk_crosses {i : NurimeizuInstance} (hr : rows i = 1) {S : Set (Cell i)}
    (c : ℕ) {u v : S} (p : ((gridGraph i).induce S).Walk u v) :
    (u.1.2 : ℕ) < c → c < v.1.2 → ∃ w ∈ p.support, (w.1.2 : ℕ) = c := by
  induction p with
  | nil => intro h1 h2; omega
  | @cons u v w h p ih =>
    intro h1 h2
    have hadj := (adj_row hr u.1 v.1).1 h
    by_cases hv : (v.1.2 : ℕ) = c
    · exact ⟨v, by simp, hv⟩
    · obtain ⟨x, hx, hxc⟩ := ih (by omega) h2
      exact ⟨x, by simp [hx], hxc⟩

/-- A grid of one row whose rooms are single cells. -/
private theorem single_rooms {i : NurimeizuInstance}
    (h : ∀ p q : Cell i, room i q = room i p → p = q)
    (p q : Cell i) (hq : room i q = room i p) :
    ((gridGraph i).induce {c | room i c = room i p}).Reachable ⟨p, rfl⟩ ⟨q, hq⟩ := by
  obtain rfl := h p q hq
  rfl

/-- Two cells side by side, each its own room, from `S = (0, 0)` to `G = (0, 1)`. -/
private abbrev pair : NurimeizuInstance := ([[0, 1]], (0, 0), (0, 1), [], [])

/-- Three cells in a row, each its own room, from `(0, 0)` to `(0, 2)` with a triangle on
`(0, 1)`. -/
private abbrev blocked : NurimeizuInstance := ([[0, 1, 2]], (0, 0), (0, 2), [], [(0, 1)])

/-- Leaving every cell of `pair` white solves it: the white cells are the edge `S - G`. -/
private theorem pair_feasible : NurimeizuFeasible pair := by
  let s : Cell pair := (⟨0, by decide⟩, ⟨0, by decide⟩)
  let g : Cell pair := (⟨0, by decide⟩, ⟨1, by decide⟩)
  have hsg : ((gridGraph pair).induce (∅ : Set (Cell pair))ᶜ).Adj ⟨s, by simp⟩ ⟨g, by simp⟩ :=
    (adj_row rfl s g).2 (Or.inl rfl)
  refine ⟨∅, fun _ _ _ => by simp, fun p _ => Set.notMem_empty p, isTree_of_card ?_ ?_,
    ⟨s, g, by simp, by simp, rfl, rfl, .cons hsg .nil,
      by simp [SimpleGraph.Walk.cons_isPath_iff]; decide,
      fun c hc => by simp at hc, fun c hc => by simp at hc⟩,
    fun p q h _ => absurd q.1.isLt (by have := p.1.isLt; change ¬ (q.1 : ℕ) < 1; omega)⟩
  · have : Nonempty ↥((∅ : Set (Cell pair))ᶜ) := ⟨⟨s, by simp⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    obtain ⟨⟨⟨r1, hr1⟩, ⟨c1, hc1⟩⟩, h1⟩ := a
    obtain ⟨⟨⟨r2, hr2⟩, ⟨c2, hc2⟩⟩, h2⟩ := b
    have hr1' : r1 < 1 := hr1
    have hc1' : c1 < 2 := hc1
    have hr2' : r2 < 1 := hr2
    have hc2' : c2 < 2 := hc2
    obtain rfl : r1 = 0 := by omega
    obtain rfl : r2 = 0 := by omega
    by_cases hc : c1 = c2
    · subst hc
      rfl
    · exact SimpleGraph.Adj.reachable
        ((adj_row rfl _ _).2 (show c1 + 1 = c2 ∨ c2 + 1 = c1 by omega))
  · exact (Fintype.card_subtype_le _).trans
      (by simp only [Fintype.card_prod, Fintype.card_fin]; decide)

/-- In `blocked` the path from `(0, 0)` to `(0, 2)` must cross column `1`, the triangle. -/
private theorem blocked_not_feasible : ¬ NurimeizuFeasible blocked := by
  rintro ⟨B, -, -, -, ⟨s, g, hs, hg, hsc, hgc, W, -, -, hno⟩, -⟩
  have hs2 : (s.2 : ℕ) = 0 := congrArg Prod.snd hsc
  have hg2 : (g.2 : ℕ) = 2 := congrArg Prod.snd hgc
  obtain ⟨w, hw, hwc⟩ := walk_crosses rfl 1 W (by simp [hs2]) (by simp [hg2])
  apply hno (0, 1) (by simp) w hw
  simp [coords, hwc]

/-- The decision problem accepts `pair`. -/
example : nurimeizuDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, single_rooms (by decide), by decide, by decide⟩,
    pair_feasible⟩

/-- It rejects `blocked`, a well-formed instance whose only route crosses the triangle. -/
example : WellFormed blocked ∧ nurimeizuDec (bitEncode blocked) = false :=
  ⟨⟨by decide, single_rooms (by decide), by decide, by decide⟩, by
    simp [nurimeizuDec, bitDecode_bitEncode, blocked_not_feasible]⟩

/-- It rejects start and goal on the same cell: the one white cell is a tree and the empty path
joins `S` to `G`, so the instance is feasible, and only the distinctness check rejects it. -/
example : NurimeizuFeasible (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance) ∧
    nurimeizuDec (bitEncode (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance)) = false := by
  have hw : ¬ WellFormed (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance) := fun h =>
    absurd h.2.2.2 (by decide)
  let s : Cell (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance) :=
    (⟨0, by decide⟩, ⟨0, by decide⟩)
  have e : ∀ a b : Cell (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance), a = b := by decide
  refine ⟨⟨∅, fun _ _ _ => by simp, fun p _ => Set.notMem_empty p, isTree_of_card ?_ ?_,
    ⟨s, s, by simp, by simp, rfl, rfl, .nil, by simp, fun c hc => by simp at hc,
      fun c hc => by simp at hc⟩,
    fun p q h _ => absurd q.1.isLt (by have := p.1.isLt; change ¬ (q.1 : ℕ) < 1; omega)⟩, by
    simp [nurimeizuDec, bitDecode_bitEncode, hw]⟩
  · have : Nonempty ↥((∅ : Set (Cell (([[0]], (0, 0), (0, 0), [], []) : NurimeizuInstance)))ᶜ) :=
      ⟨⟨s, by simp⟩⟩
    exact SimpleGraph.Connected.mk fun a b => by rw [show a = b from Subtype.ext (e a.1 b.1)]
  · exact (Fintype.card_subtype_le _).trans
      (by simp only [Fintype.card_prod, Fintype.card_fin]; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : nurimeizuDec [true] = false := by
  have h : bitDecode (α := NurimeizuInstance) [true] = none := rfl
  simp [nurimeizuDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nurimeizu
