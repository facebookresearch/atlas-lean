/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EllipticCurve.CharacterCount

import Mathlib.Algebra.Field.ZMod

open WeierstrassCurve.Affine
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example : Nat.card (Point (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve.Affine (ZMod 5))) = 9 := by
  have h := natCard_short_eq_character_sum (F := ZMod 5) (by rw [ZMod.ringChar_zmod_n]; decide)
    1 1 (by decide)
  have he : (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 3 + 1 * x + 1)) = 3 := by decide +kernel
  rw [he, ZMod.card] at h
  exact_mod_cast h
