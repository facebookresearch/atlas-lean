/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortBishopGraph

open MetaMathlibExt

-- These half-turn partners are adjacent and both lie on a diagonal through the centre.
example : (bishopGraph 3 5).Adj (0, 1) (2, 3) := by decide

example : (bishopGraph 3 5).Adj (1, 2) (0, 1) := by decide

example : (bishopGraph 3 5).Adj (1, 2) (2, 3) := by decide

example : ¬ (bishopGraph 3 5).Adj (0, 0) (2, 4) := by decide

example : ¬ (bishopGraph 1 3).Adj (0, 0) (0, 2) := by decide

example : SnortFirstPlayerWins (bishopGraph 1 1) := by
  unfold SnortFirstPlayerWins
  decide

example : ¬ SnortSecondPlayerWins (bishopGraph 1 1) := by
  rw [snortSecondPlayerWins_bishopGraph_iff 1 1 (by decide) (by decide)]
  decide

example : ¬ SnortSecondPlayerWins (bishopGraph 1 3) := by
  rw [snortSecondPlayerWins_bishopGraph_iff 1 3 (by decide) (by decide)]
  decide

example : SnortSecondPlayerWins (bishopGraph 1 4) :=
  (snortSecondPlayerWins_bishopGraph_iff 1 4 (by decide) (by decide)).2 (Or.inr ⟨2, rfl⟩)

example : ¬ SnortSecondPlayerWins (bishopGraph 3 5) := by
  rw [snortSecondPlayerWins_bishopGraph_iff 3 5 (by decide) (by decide)]
  decide

example : SnortSecondPlayerWins (bishopGraph 2 3) :=
  (snortSecondPlayerWins_bishopGraph_iff 2 3 (by decide) (by decide)).2 (Or.inl ⟨1, rfl⟩)

example : SnortSecondPlayerWins (bishopGraph 3 2) :=
  (snortSecondPlayerWins_bishopGraph_iff 3 2 (by decide) (by decide)).2 (Or.inr ⟨1, rfl⟩)
