/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SquareGridQuarterTurnEven

open MetaMathlibExt

-- Model the paper's forward turn directly so the finite checks need no ATLAS definitions.
private abbrev forwardCell (c : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (-1 - c.2, c.1)

example : forwardCell (0, 0) = (1, 0) ∧ forwardCell (1, 0) = (1, 1) ∧
    forwardCell (1, 1) = (0, 1) ∧ forwardCell (0, 1) = (0, 0) := by decide

-- With unchanged designs, the four-cycle forces a fixed tiling to be constant.
private theorem forwardCount_two :
    (Finset.univ.filter fun F : ZMod 2 × ZMod 2 → Bool =>
      ∀ c, F (forwardCell c) = F c).card = 2 := by decide +kernel

-- Compare the public count on the same board with the independently enumerated count.
example : fixedTilingCount (cellR 2) (1 : Equiv.Perm Bool) =
    (Finset.univ.filter fun F : ZMod 2 × ZMod 2 → Bool => ∀ c, F (forwardCell c) = F c).card := by
  rw [forwardCount_two, squareGrid_r_even 2 1 (by simp) (by decide)]
  decide
