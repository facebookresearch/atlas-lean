/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ProductFrames

open Cslib.Modal.ProductFrame

private def advance (x y : Nat) : Prop := y = x + 1
private def jump (x y : Nat) : Prop := y = x + 2

-- The two orders use different intermediate worlds, but both reach (1, 2).
example : ∃ z, Vertical jump (0, 0) z ∧ Horizontal advance z (1, 2) :=
  (horizontal_vertical_commute advance jump (0, 0) (1, 2)).mp
    ⟨(1, 0), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- Completing the square uses the two forward steps, not their converses.
example : ∃ w, Vertical jump (1, 0) w ∧ Horizontal advance (0, 2) w := by
  have h : Horizontal advance (0, 0) (1, 0) := ⟨rfl, rfl⟩
  have v : Vertical jump (0, 0) (0, 2) := ⟨rfl, rfl⟩
  exact church_rosser h v

-- A two-step path cannot reach an endpoint with the wrong second coordinate.
example : ¬ ∃ z, Horizontal advance (0, 0) z ∧ Vertical jump z (1, 3) := by
  intro h
  have hwrong : jump 0 3 := ((horizontal_then_vertical_iff advance jump (0, 0) (1, 3)).mp h).2
  exact (by decide : 3 ≠ 2) hwrong
