/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NPuzzleShortestSolutionDefs

namespace MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NPuzzleShortestSolutionInstance) :
    nPuzzleShortestSolutionDec (bitEncode i) = true ↔
      WellFormed i ∧ NPuzzleShortestSolutionFeasible i := by
  simp [nPuzzleShortestSolutionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := NPuzzleShortestSolutionInstance

/-- Adjacency in the `2 × 2` board: cells sharing a side. -/
private theorem adj_two (x y : Fin 2 × Fin 2) :
    (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2).Adj x y ↔
      (x.1 = y.1 ∧ ((x.2 : ℕ) + 1 = y.2 ∨ (y.2 : ℕ) + 1 = x.2)) ∨
        (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1)) := by
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

/-- The start `0 1 / 2 3`. -/
private abbrev start : List (List ℕ) := [[0, 1], [2, 3]]

/-- The target `1 0 / 2 3`, one move from `start`. -/
private abbrev target : List (List ℕ) := [[1, 0], [2, 3]]

/-- One move suffices for `start → target`. -/
private abbrev yes : NPuzzleShortestSolutionInstance := (2, start, target, 1)

/-- No move is allowed for `start → target`. -/
private abbrev no : NPuzzleShortestSolutionInstance := (2, start, target, 0)

/-- Both boards list `0, 1, 2, 3` once. -/
private theorem wf (k : ℕ) : WellFormed ((2, start, target, k) : Inst) := by
  unfold WellFormed; dsimp only; decide

/-- A configuration reads its rows; a missing cell reads as `0`. -/
example : config 2 start (⟨1, by decide⟩, ⟨0, by decide⟩) = 2 ∧
    config 2 [[5]] (⟨1, by decide⟩, ⟨1, by decide⟩) = 0 := by decide

/-- Sliding the `1` left into the hole is one move. -/
private theorem one_move : Move 2 (config 2 start) (config 2 target) := by
  refine ⟨(0, 0), (0, 1), (adj_two _ _).2 (Or.inl ⟨rfl, Or.inl rfl⟩), rfl, ?_⟩
  funext x
  revert x
  decide

/-- The decision problem accepts `yes`. -/
example : nPuzzleShortestSolutionDec (bitEncode yes) = true := by
  refine (dec_bitEncode _).2 ⟨wf 1, 1, le_rfl, fun j => if j = 0 then config 2 start
    else config 2 target, rfl, rfl, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact one_move

/-- With no move the start would have to equal the target, and the two differ at `(0, 0)`. -/
private theorem no_infeasible : ¬ NPuzzleShortestSolutionFeasible no := by
  rintro ⟨m, hm, f, h0, hm', -⟩
  obtain rfl : m = 0 := Nat.le_zero.1 hm
  have := congrFun (h0.symm.trans hm') (⟨0, by decide⟩, ⟨0, by decide⟩)
  revert this
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ nPuzzleShortestSolutionDec (bitEncode no) = false :=
  ⟨wf 0, by simp [nPuzzleShortestSolutionDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A `1 × 1` board has no two side-adjacent cells, so it has no move. -/
example (a b : Fin 1 × Fin 1 → ℕ) : ¬ Move 1 a b := by
  rintro ⟨x, y, h, -⟩
  exact h.ne (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- A board with two holes, as start and target, with no move allowed. -/
private abbrev twoHoles : NPuzzleShortestSolutionInstance :=
  (2, [[0, 0], [2, 3]], [[0, 0], [2, 3]], 0)

/-- A board with two holes is malformed, although zero moves take it to itself. -/
example : NPuzzleShortestSolutionFeasible twoHoles ∧
    nPuzzleShortestSolutionDec (bitEncode twoHoles) = false := by
  have hw : ¬ WellFormed twoHoles := by
    unfold WellFormed; decide
  exact ⟨⟨0, le_rfl, fun _ => config 2 [[0, 0], [2, 3]], rfl, rfl, fun j hj => absurd hj
    (Nat.not_lt_zero _)⟩, by simp [nPuzzleShortestSolutionDec, bitDecode_bitEncode, hw]⟩

/-- The board side `0` is malformed. -/
example : ¬ WellFormed ((0, [], [], 0) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : nPuzzleShortestSolutionDec [true] = false := by
  have h : bitDecode (α := NPuzzleShortestSolutionInstance) [true] = none := rfl
  simp [nPuzzleShortestSolutionDec, h]

end MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution
