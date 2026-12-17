/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ZigZagNumberlinkDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ZigZagNumberlinkInstance) :
    zigZagNumberlinkDec (bitEncode i) = true ↔ WellFormed i ∧ ZigZagNumberlinkFeasible i := by
  simp [zigZagNumberlinkDec, bitDecode_bitEncode]

/-- The number of columns is the length of the first row, and a missing square reads as `0`. -/
example : cols [[1, 1], [0]] = 2 ∧ square [[1, 1], [0]] (⟨1, by decide⟩, ⟨1, by decide⟩) = 0 :=
  ⟨rfl, rfl⟩

/-- The `1 × 2` board with both squares a terminal of pair `1`. -/
private abbrev pair : ZigZagNumberlinkInstance := [[1, 1]]

/-- The two squares of the `1 × 2` board share a side. -/
private theorem pair_adj (s t : Fin (rows pair) × Fin (cols pair)) (h : s ≠ t) :
    (Grid pair).Adj s t := by
  fin_cases s <;> fin_cases t <;> simp_all [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

/-- The edge between the two terminals covers the `1 × 2` board: accepted. -/
example : zigZagNumberlinkDec (bitEncode pair) = true := by
  have hw : WellFormed pair := by unfold WellFormed; decide
  have hf : ZigZagNumberlinkFeasible pair := by
    refine ⟨fun _ => 1, fun _ => ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), by decide, rfl⟩,
      fun s t _ _ hst => ⟨.cons (pair_adj s t hst) .nil, by simp [SimpleGraph.Walk.isPath_def, hst],
        fun x => ?_⟩⟩
    have hs : square pair s = 1 := by fin_cases s <;> rfl
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false, hs, iff_true]
    fin_cases s <;> fin_cases t <;> fin_cases x <;> simp_all
  simp [zigZagNumberlinkDec, bitDecode_bitEncode, hw, hf]

/-- A walk in a grid that starts at or left of column `k` and ends at or right of it passes a
square of column `k`. -/
private theorem walk_hits_col {m n : ℕ} {u v : Fin m × Fin n}
    (p : (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).Walk u v) (k : ℕ)
    (hu : (u.2 : ℕ) ≤ k) (hv : k ≤ v.2) : ∃ x ∈ p.support, (x.2 : ℕ) = k := by
  revert hu hv
  induction p with
  | @nil w => intro hu hv; exact ⟨w, by simp, by omega⟩
  | @cons a b c h q ih =>
    intro hu hv
    by_cases hk : (a.2 : ℕ) = k
    · exact ⟨a, by simp, hk⟩
    · have hb : (b.2 : ℕ) ≤ k := by
        rw [SimpleGraph.boxProd_adj] at h
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · rw [← h2]; omega
        · rw [SimpleGraph.pathGraph_adj] at h1; omega
      obtain ⟨x, hx, hxk⟩ := ih hb hv
      exact ⟨x, by simp [hx], hxk⟩

/-- The board `1 2 1 2`. -/
private abbrev crossed : ZigZagNumberlinkInstance := [[1, 2, 1, 2]]

/-- The square in column `c` of the board `1 2 1 2`. -/
private abbrev at_ (c : ℕ) (h : c < 4) : Fin (rows crossed) × Fin (cols crossed) :=
  (⟨0, by decide⟩, ⟨c, h⟩)

/-- On the board `1 2 1 2` the path joining the `1`s passes the square of column `1`, which the
path joining the `2`s starts at: the two paths would share a square. -/
private theorem crossed_infeasible : ¬ ZigZagNumberlinkFeasible crossed := by
  rintro ⟨owner, -, h⟩
  obtain ⟨p, -, hp⟩ := h (at_ 0 (by decide)) (at_ 2 (by decide)) (by decide) rfl (by decide)
  obtain ⟨q, -, hq⟩ := h (at_ 1 (by decide)) (at_ 3 (by decide)) (by decide) rfl (by decide)
  obtain ⟨x, hx, hxk⟩ := walk_hits_col p 1 (by simp) (by simp)
  have hx0 : (x.1 : ℕ) = 0 := by
    have := x.1.2
    change (x.1 : ℕ) < 1 at this
    omega
  have hx1 : x = at_ 1 (by decide) := Prod.ext (Fin.ext hx0) (Fin.ext hxk)
  have h1 := (hp x).1 hx
  have h2 := (hq (at_ 1 (by decide))).1 q.start_mem_support
  rw [hx1] at h1
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The decision problem rejects the well-formed board `1 2 1 2`. -/
example : WellFormed crossed ∧ zigZagNumberlinkDec (bitEncode crossed) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [zigZagNumberlinkDec, bitDecode_bitEncode, crossed_infeasible]⟩

/-- A label on only one square is malformed. -/
example : ¬ WellFormed [[1, 0]] := by unfold WellFormed; decide

/-- A ragged board is malformed: its second row is shorter than the first. -/
example : ¬ WellFormed [[1, 1], [0]] := by unfold WellFormed; decide

/-- A board without rows, or without columns, is malformed. -/
example : ¬ WellFormed [] ∧ ¬ WellFormed [[]] :=
  ⟨by unfold WellFormed; decide, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : zigZagNumberlinkDec [true] = false := by
  have h : bitDecode (α := ZigZagNumberlinkInstance) [true] = none := rfl
  simp [zigZagNumberlinkDec, h]

end MetaMathlibExt.Complexity.NPComplete.ZigZagNumberlink
