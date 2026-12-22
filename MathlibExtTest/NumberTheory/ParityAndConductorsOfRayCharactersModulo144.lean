/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ParityAndConductorsOfRayCharactersModulo144

import Mathlib

example : ∃ f : (ZMod 2 × ZMod 4 × ZMod 6) → ZMod 144,
    ∀ x y, f (x + y) = f x * f y := by
  let f (x : ZMod 2 × ZMod 4 × ZMod 6) : ZMod 144 :=
    ((81 * (15 ^ x.1.val * 3 ^ x.2.1.val % 16) + 64 * (2 ^ x.2.2.val % 9) : ℕ) : ZMod 144)
  exact ⟨f, MetaMathlibExt.parity_and_conductors_of_ray_characters_modulo_144.2.1⟩
