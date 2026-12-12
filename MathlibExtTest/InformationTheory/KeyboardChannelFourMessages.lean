/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.KeyboardChannelFourMessages
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- Packing the four code letters at the left of the row gives six errors per forty.
-- The optimal positioning cuts that count to one, and the bound holds for all decoders.
example : let W := fun x y : Fin 9 => if x = y then (if x = 0 ∨ x = 8 then 9 else 8)
      else if x.val + 1 = y.val ∨ y.val + 1 = x.val then 1 else (0 : ℕ)
    let S := fun (f : Fin 4 → Fin 9) (g : Fin 9 → Fin 4) =>
      ∑ m, ∑ y, if g y = m then W (f m) y else 0
    S ![0,1,2,3] ![0,1,2,3,3,3,3,3,3] = 34 ∧
      IsLeast {n : ℕ | ∃ f g, n = 40 - S f g} 1 := by
  intro W S
  have h := keyboard_channel_four_messages
  refine ⟨by decide, ⟨⟨![0,3,5,8], ![0,0,1,1,1,2,2,3,3], ?_⟩, ?_⟩⟩
  · have eq : S ![0,3,5,8] ![0,0,1,1,1,2,2,3,3] = 39 := h.2.1
    omega
  · rintro _ ⟨f,g,rfl⟩; have b : S f g ≤ 39 := h.2.2 f g; omega
