/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KakuroDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Kakuro

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KakuroInstance) :
    kakuroDec (bitEncode i) = true ↔ WellFormed i ∧ KakuroFeasible i := by
  simp [kakuroDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := KakuroInstance

/-- A `2 × 2` board of white boxes with row sums `a`, `d` and column sums `b`, `c`. -/
private abbrev board (a b c d : ℕ) : Inst :=
  [[(true, a, b), (true, 0, c)], [(true, d, 0), (true, 0, 0)]]

/-- The well-formed `2 × 2` board with row sums `3, 7` and column sums `4, 6`. -/
private abbrev yes : Inst := board 3 4 6 7

/-- The same board with first row sum `2`. -/
private abbrev no : Inst := board 2 4 6 7

/-- Line lengths are counted along consecutive white boxes. -/
example : hLen yes 0 0 = 2 ∧ hLen yes 0 1 = 1 ∧ vLen yes 0 0 = 2 := by decide

/-- A box off the board reads as black without sums. -/
example : box yes 5 5 = (false, 0, 0) := rfl

/-- Every box of the board is white. -/
private theorem all_white (a b c d : ℕ) (x : Fin 2 × Fin 2) :
    IsWhite (board a b c d) x.1 x.2 := by
  fin_cases x <;> rfl

/-- The white boxes of a `2 × 2` white board are connected: they are the whole grid. -/
private theorem connected (a b c d : ℕ) :
    ((Grid (board a b c d)).induce {x | IsWhite (board a b c d) x.1 x.2}).Connected := by
  have hs : {x : Fin (rows (board a b c d)) × Fin (cols (board a b c d)) |
      IsWhite (board a b c d) x.1 x.2} = Set.univ :=
    Set.eq_univ_of_forall fun x => all_white a b c d x
  rw [hs]
  exact (SimpleGraph.induceUnivIso _).connected_iff.2
    ((SimpleGraph.connected_pathGraph_add_one 1).boxProd
      (SimpleGraph.connected_pathGraph_add_one 1))

/-- The board with sums `3 4 6 7` is well formed: lines of length `2` start in row and column `0`,
and sums are stored only there. -/
private theorem yes_wellFormed : WellFormed (board 3 4 6 7) := by
  have h₁ : ∀ r < rows (board 3 4 6 7), ∀ c < cols (board 3 4 6 7),
      HStart (board 3 4 6 7) r c → 2 ≤ hLen (board 3 4 6 7) r c := by unfold HStart IsWhite; decide
  have h₂ : ∀ r < rows (board 3 4 6 7), ∀ c < cols (board 3 4 6 7),
      VStart (board 3 4 6 7) r c → 2 ≤ vLen (board 3 4 6 7) r c := by unfold VStart IsWhite; decide
  have h₃ : ∀ r < rows (board 3 4 6 7), ∀ c < cols (board 3 4 6 7),
      ¬ HStart (board 3 4 6 7) r c → (box (board 3 4 6 7) r c).2.1 = 0 := by
    unfold HStart IsWhite; decide
  have h₄ : ∀ r < rows (board 3 4 6 7), ∀ c < cols (board 3 4 6 7),
      ¬ VStart (board 3 4 6 7) r c → (box (board 3 4 6 7) r c).2.2 = 0 := by
    unfold VStart IsWhite; decide
  exact ⟨by decide, by decide, by decide, fun r hr c hc =>
    ⟨h₁ r hr c hc, h₂ r hr c hc, h₃ r hr c hc, h₄ r hr c hc⟩, connected 3 4 6 7⟩

/-- The board with sums `2 4 6 7` is well formed: lines of length `2` start in row and column `0`,
and sums are stored only there. -/
private theorem no_wellFormed : WellFormed (board 2 4 6 7) := by
  have h₁ : ∀ r < rows (board 2 4 6 7), ∀ c < cols (board 2 4 6 7),
      HStart (board 2 4 6 7) r c → 2 ≤ hLen (board 2 4 6 7) r c := by unfold HStart IsWhite; decide
  have h₂ : ∀ r < rows (board 2 4 6 7), ∀ c < cols (board 2 4 6 7),
      VStart (board 2 4 6 7) r c → 2 ≤ vLen (board 2 4 6 7) r c := by unfold VStart IsWhite; decide
  have h₃ : ∀ r < rows (board 2 4 6 7), ∀ c < cols (board 2 4 6 7),
      ¬ HStart (board 2 4 6 7) r c → (box (board 2 4 6 7) r c).2.1 = 0 := by
    unfold HStart IsWhite; decide
  have h₄ : ∀ r < rows (board 2 4 6 7), ∀ c < cols (board 2 4 6 7),
      ¬ VStart (board 2 4 6 7) r c → (box (board 2 4 6 7) r c).2.2 = 0 := by
    unfold VStart IsWhite; decide
  exact ⟨by decide, by decide, by decide, fun r hr c hc =>
    ⟨h₁ r hr c hc, h₂ r hr c hc, h₃ r hr c hc, h₄ r hr c hc⟩, connected 2 4 6 7⟩

/-- `1 2 / 3 4` fills the board: rows `3, 7`, columns `4, 6`, no repeats: accepted. -/
example : kakuroDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨yes_wellFormed, fun r c => 2 * r + c + 1,
    by unfold IsWhite; decide, by unfold HStart IsWhite hLine; decide,
    by unfold VStart IsWhite vLine; decide⟩

/-- Two different numbers from `1` to `9` sum to at least `3`, so the first row cannot sum to
`2`. -/
private theorem no_infeasible : ¬ KakuroFeasible no := by
  rintro ⟨f, hr, hh, -⟩
  have h00 := hr 0 (by decide) 0 (by decide) (all_white 2 4 6 7 (0, 0))
  have h01 := hr 0 (by decide) 1 (by decide) (all_white 2 4 6 7 (0, 1))
  have hl : hLine no f 0 0 = [f 0 0, f 0 1] := by
    simp only [hLine, show hLen no 0 0 = 2 by decide]
    rfl
  obtain ⟨hs, hd⟩ := hh 0 (by decide) 0 (by decide) (by unfold HStart IsWhite; decide)
  rw [hl] at hs hd
  simp [box] at hs hd
  omega

/-- The decision problem rejects the well-formed board with first row sum `2`. -/
example : WellFormed no ∧ kakuroDec (bitEncode no) = false := by
  refine ⟨no_wellFormed, ?_⟩
  cases h : kakuroDec (bitEncode no)
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 no_infeasible

/-- A line of one white box is malformed, although `5` fills it. -/
example : KakuroFeasible [[(true, 5, 5)]] ∧ ¬ WellFormed ([[(true, 5, 5)]] : Inst) := by
  refine ⟨⟨fun _ _ => 5, by unfold IsWhite; decide, by unfold HStart IsWhite hLine; decide,
    by unfold VStart IsWhite vLine; decide⟩, fun h => ?_⟩
  exact absurd ((h.2.2.2.1 0 (by decide) 0 (by decide)).1 (by unfold HStart IsWhite; decide))
    (by decide)

/-- A sum stored where no line starts is malformed. -/
example : ¬ WellFormed (board 3 4 6 7 |>.modifyHead fun row => row.set 1 (true, 9, 6)) := by
  intro h
  exact absurd ((h.2.2.2.1 0 (by decide) 1 (by decide)).2.2.1
    (by unfold HStart IsWhite; decide)) (by decide)

/-- A ragged board is malformed. -/
example : ¬ WellFormed ([[(true, 3, 4), (true, 0, 6)], [(true, 7, 0)]] : Inst) := fun h =>
  absurd h.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : kakuroDec [true] = false := by
  have h : bitDecode (α := KakuroInstance) [true] = none := rfl
  simp [kakuroDec, h]

end MetaMathlibExt.Complexity.NPComplete.Kakuro
