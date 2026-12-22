/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConductorNinetyOneIsogenyTamagawaProducts

import Mathlib

example :
    let W : WeierstrassCurve ℤ := ⟨0, 1, 1, 13, 42⟩
    padicValNat 7 W.Δ.natAbs * padicValNat 13 W.Δ.natAbs = 9 ∧
      (∀ t : ZMod 13, t ^ 2 = 1 ↔ t = 1 ∨ t = 12) := by
  intro W
  obtain ⟨hd, _, _, _, _, _, s, _⟩ :=
    MetaMathlibExt.conductor_ninety_one_isogeny_tamagawa_products true
  change W.Δ = -(91 ^ 3) at hd
  exact ⟨by rw [hd]; decide +kernel, by simpa using s⟩
