/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SnortRookGraph
import Mathlib.Data.Fin.Rev

open MetaMathlibExt SimpleGraph

-- Every reflection pair on the 2 × 2 board consists of distinct, nonadjacent cells.
example : ∀ v : Fin 2 × Fin 2,
    v ≠ (v.1.rev, v.2.rev) ∧ ¬ (rookGraph 2 2).Adj v (v.1.rev, v.2.rev) := by
  simp only [rookGraph_adj]
  decide

-- On a 3 × 3 board all cells in the middle row or column are the center or adjacent to it.
example : ∀ v : Fin 3 × Fin 3, v.1 = 1 ∨ v.2 = 1 →
    v = (1, 1) ∨ (rookGraph 3 3).Adj (1, 1) v := by
  simp only [rookGraph_adj]
  decide

-- The remaining 3 × 3 cells are paired outside both deleted lines.
example : ∀ v : Fin 3 × Fin 3, v.1 ≠ 1 → v.2 ≠ 1 →
    v.1.rev ≠ 1 ∧ v.2.rev ≠ 1 ∧ v ≠ (v.1.rev, v.2.rev) ∧
      ¬ (rookGraph 3 3).Adj v (v.1.rev, v.2.rev) := by
  simp only [rookGraph_adj]
  decide

-- For mixed parity, the middle row is removed. Reflecting just the row coordinate
-- does not suffice: the two cells would still share a column.
example : (rookGraph 3 2).Adj (0, 0) (2, 0) ∧ ¬ (rookGraph 3 2).Adj (0, 0) (2, 1) := by
  simp only [rookGraph_adj]
  decide

-- On the 1 × 2 board there is no legal answer to opening at the first cell.
example : ∀ v : Fin 1 × Fin 2, v = (0, 0) ∨ (rookGraph 1 2).Adj (0, 0) v := by
  simp only [rookGraph_adj]
  decide

example : SnortSecondPlayerWins (rookGraph 2 2) :=
  (snortSecondPlayerWins_rookGraph_iff 2 2 (by decide) (by decide)).2 (by decide)

example : ¬ SnortSecondPlayerWins (rookGraph 3 3) := by
  rw [snortSecondPlayerWins_rookGraph_iff 3 3 (by decide) (by decide)]
  decide

example : ¬ SnortSecondPlayerWins (rookGraph 1 2) := by
  rw [snortSecondPlayerWins_rookGraph_iff 1 2 (by decide) (by decide)]
  decide
