/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.Simultaneous

open OrderHom.Simultaneous

private def readOr (P : Prop) : Prop × Prop →o Prop :=
  ⟨fun v => P ∨ v.2, fun _ _ h => Or.imp_right h.2⟩

private def readFirst : Prop × Prop →o Prop := ⟨Prod.fst, fun _ _ h => h.1⟩

private theorem leastResponse_readFirst (P : Prop) : leastResponse readFirst P = P := by
  exact le_antisymm ((secondFiber readFirst P).lfp_le le_rfl)
    ((secondFiber readFirst P).le_lfp fun _ h => h)

private theorem greatestResponse_readFirst (P : Prop) : greatestResponse readFirst P = P := by
  exact le_antisymm ((secondFiber readFirst P).gfp_le fun _ h => h)
    ((secondFiber readFirst P).le_gfp le_rfl)

-- The first equation reads the second coordinate and the second reads the first.
example (P : Prop) : ((readOr P).prod readFirst).lfp = (P, P) := by
  have first : (withRight (readOr P) (leastResponse readFirst)).lfp = P := by
    apply le_antisymm
    · apply OrderHom.lfp_le
      change (P ∨ leastResponse readFirst P) → P
      rw [leastResponse_readFirst]
      exact fun h => h.elim id id
    · apply OrderHom.le_lfp
      intro Q h hp
      exact h (Or.inl hp)
  rw [lfp_prod, first, leastResponse_readFirst]

-- In particular, taking P = False gives distinct least and greatest simultaneous solutions.
example (P : Prop) : ((readOr P).prod readFirst).gfp = (True, True) := by
  have first : (withRight (readOr P) (greatestResponse readFirst)).gfp = True := by
    apply le_antisymm (fun _ => trivial)
    apply OrderHom.le_gfp
    change True → P ∨ greatestResponse readFirst True
    rw [greatestResponse_readFirst]
    exact Or.inr
  rw [gfp_prod, first, greatestResponse_readFirst]
