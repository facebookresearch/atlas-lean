/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModEightCharacterGaussTable

open MetaMathlibExt Complex

example : ∃ χ : DirichletCharacter ℂ 8, ¬χ.IsPrimitive ∧ gaussSum χ ZMod.stdAddChar = 0 ∧
    gaussSum χ (ZMod.stdAddChar.mulShift (2 : ZMod 8)) = 4 * I := by
  obtain ⟨c,_,h,g,t⟩ := mod_eight_character_gauss_table
  exact ⟨c 1,fun H ↦ (by decide : ¬2 ≤ (1 : Fin 4).val) ((h 1).mp H),g 1,t⟩
