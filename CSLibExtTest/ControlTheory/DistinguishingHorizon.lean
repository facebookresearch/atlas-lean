/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.DistinguishingHorizon
import Mathlib.Data.Fintype.Basic

namespace ControlTheory

private def revealZero : Cslib.FLTS Bool ℕ := ⟨fun _ u ↦ u == 0⟩
private def alwaysQuiet : Cslib.FLTS Unit ℕ := ⟨fun _ _ ↦ ()⟩

example (input : ℕ → ℕ) : trajectory revealZero false input 0 = false := by simp

-- Different state carriers share an infinite input alphabet.
example : ∃ n < 2, ∃ input : ℕ → ℕ, trajectory revealZero false input n ≠ false := by
  have seen : ∃ (n : ℕ) (input : ℕ → ℕ), trajectory revealZero false input n ≠
      (fun _ : Unit ↦ false) (trajectory alwaysQuiet () input n) := by
    refine ⟨0 + 1, fun _ ↦ 0, ?_⟩
    rw [trajectory_succ]
    decide
  simpa using shortDistinguishingTrajectory revealZero alwaysQuiet id (fun _ ↦ false) false () seen

private def copyNat : Cslib.FLTS ℕ ℕ := ⟨fun _ u ↦ u⟩
private def twoZeros (n : ℕ) : ℕ := if n < 2 then 0 else 5

-- Deleting one returning step at a nonzero start brings the value five forward.
example : trajectory copyNat 19 (skipInputBlock twoZeros 1 1) 2 = 5 := by
  have h₁ : trajectory copyNat 19 twoZeros 1 = 0 := trajectory_succ copyNat 19 twoZeros 0
  have h₂ : trajectory copyNat 19 twoZeros 2 = 0 := trajectory_succ copyNat 19 twoZeros 1
  have h := trajectory_skipInputBlock_add copyNat 19 twoZeros 1 1 (h₂.trans h₁.symm) 1
  exact h.trans (trajectory_succ copyNat 19 twoZeros 2)

end ControlTheory
