/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshTranslationPhaseRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (nz : ∀ S, boolFourierCoeff n f S ≠ 0) :
    ∃! z : BoolCube n, f=fun x => f (cubeMul x z) := by
  apply (walsh_translation_phase_recovery f f nz).mpr; exact ⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩
