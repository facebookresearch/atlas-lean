/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortKnightGraph

open MetaMathlibExt

-- Both orientations of the knight move occur on the boards used below.
example : (knightGraph 2 3).Adj (0, 0) (1, 2) := by decide

example : (knightGraph 3 2).Adj (0, 0) (2, 1) := by decide

example : (knightGraph 3 3).Adj (0, 0) (1, 2) := by decide

-- The half-turn can move both coordinates without giving a knight move.
example : ¬ (knightGraph 3 3).Adj (0, 0) (2, 2) := by decide

example : SnortSecondPlayerWins (knightGraph 2 3) :=
  (snortSecondPlayerWins_knightGraph_iff 2 3 (by decide) (by decide)).2 (Or.inl ⟨1, rfl⟩)

example : SnortSecondPlayerWins (knightGraph 3 2) :=
  (snortSecondPlayerWins_knightGraph_iff 3 2 (by decide) (by decide)).2 (Or.inr ⟨1, rfl⟩)

example : ¬ SnortSecondPlayerWins (knightGraph 3 3) := by
  rw [snortSecondPlayerWins_knightGraph_iff 3 3 (by decide) (by decide)]
  decide

-- On a single square the first player makes the only move.
example : SnortFirstPlayerWins (knightGraph 1 1) := by
  unfold SnortFirstPlayerWins
  decide

example : ¬ SnortSecondPlayerWins (knightGraph 1 1) := by
  rw [snortSecondPlayerWins_knightGraph_iff 1 1 (by decide) (by decide)]
  decide
