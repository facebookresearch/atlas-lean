/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CylinderHalfTurnEven

/-! # Tests for the half-turn on an even-height cylinder -/

open MetaMathlibExt

-- Count from the fixed-tiling predicate, independently of the closed formula.
-- On the 3 × 2 cylinder the swap fixes no tile, but each cell has a distinct partner.
private theorem threeByTwo (a : ZMod 3) :
    fixedTilingCount (fun c => cellR2 3 2 (c.1 + a, c.2)) (Equiv.swap (0 : Fin 2) 1) = 8 := by
  revert a
  decide +kernel

example : cylinderShiftSum 3 2 (cellR2 3 2) (Equiv.swap (0 : Fin 2) 1) = 24 := by
  simp [cylinderShiftSum, threeByTwo, ZMod.card]

-- Counts alone cannot distinguish shifting before the turn from shifting afterwards. Mark
-- column 0 on the first row and all but column 1 on the second: only shift 1 works with the swap.
example : let F := fun c : ZMod 3 × ZMod 2 =>
            if c.2 = 0 then decide (c.1 = 0) else decide (c.1 ≠ 1)
    ∀ a : ZMod 3, (∀ c, F (cellR2 3 2 (c.1 + a, c.2)) = !F c) ↔ a = 1 := by
  decide +kernel

-- With three designs and the identity action, each of the two cell pairs has three choices.
example : cylinderShiftSum 2 2 (cellR2 2 2) (1 : Equiv.Perm (Fin 3)) = 18 := by
  rw [cylinderShiftSum]
  decide +kernel

-- At odd height the argument can fail: the unique cell is fixed, but neither design is.
example : cylinderShiftSum 1 1 (cellR2 1 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
  rw [cylinderShiftSum]
  decide +kernel

-- Even width does not suffice: at height one, one shift fixes both cells.
example : cylinderShiftSum 2 1 (cellR2 2 1) (Equiv.swap (0 : Fin 2) 1) = 2 := by
  rw [cylinderShiftSum]
  decide +kernel

-- Without involutivity, even a cell pair need not admit any design: cycling three designs
-- twice fixes none of them.
example : cylinderShiftSum 1 2 (cellR2 1 2)
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 0 := by
  rw [cylinderShiftSum]
  decide +kernel

-- A positive-area board admits no tilings from the empty design set.
example : cylinderShiftSum 1 2 (cellR2 1 2) (1 : Equiv.Perm (Fin 0)) = 0 := by
  rw [cylinderShiftSum]
  decide +kernel

-- The closed formula is available to a client of the proved library, at arbitrary width.
example {T : Type*} [Fintype T] [DecidableEq T] (n : ℕ) [NeZero n]
    (σ : Equiv.Perm T) (hσ : σ ^ 2 = 1) :
    cylinderShiftSum n 2 (cellR2 n 2) σ = n * Fintype.card T ^ n := by
  simpa using cylinder_r2_m_even n 2 σ hσ (by decide)
