/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoStateNoiseLumping
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (bin : ∀ x, f x = 0 ∨ f x = 1)
    (nc : ∃ x y, f x ≠ f y) (S T : Finset (Fin n)) (hs : S.Nonempty) (ht : T.Nonempty)
    (a : boolFourierCoeff n f S ≠ 0) (b : boolFourierCoeff n f T ≠ 0) (ne : S.card ≠ T.card) :
    ∃ x y, f x = f y ∧ boolNoiseOp (1/2) f x ≠ boolNoiseOp (1/2) f y := by
  by_contra! h
  obtain ⟨k, ⟨_, lev⟩,
    _⟩ := (two_state_noise_lumping f bin nc (1/2) (by constructor <;> norm_num)).1.mp h
  exact ne ((lev S hs a).trans (lev T ht b).symm)
