/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.DirectionalStencil
import Mathlib.Tactic.NormNum

open MathlibExt.Numerical.CFL

private def shiftStep (d : ℤ) (u : ℤ → ℤ) (j : ℤ) : ℤ := u (j + d)

private theorem shift_local (d : ℤ) :
    IsIntervalLocalStencil (fun (j k : ℤ) => j + k) d d (shiftStep d) := by
  intro u v j agree
  exact agree d le_rfl le_rfl

-- Three left reads require agreement only at offset -3, not at the centre or to its right.
example (u v : ℤ → ℤ) (h : u (-3) = v (-3)) :
    advance (fun _ => shiftStep (-1)) 3 u 0 = advance (fun _ => shiftStep (-1)) 3 v 0 := by
  have hlocal := advance_isIntervalLocalStencil (fun (j k : ℤ) => j + k) Int.add_zero
    Int.add_assoc (fun _ => shiftStep (-1)) (fun _ => -1) (fun _ => -1)
    (fun _ => shift_local (-1)) 3
  apply hlocal
  intro k h₁ h₂
  norm_num [Finset.sum_range_succ] at h₁ h₂
  have hk : k = -3 := le_antisymm h₂ h₁
  simpa only [zero_add, hk] using h

-- Adding signed offsets preserves cancellation rather than adding absolute radii.
example (u v : ℤ → ℤ) (j : ℤ) (h : u (j + 1) = v (j + 1)) :
    shiftStep (-1) (shiftStep 2 u) j = shiftStep (-1) (shiftStep 2 v) j := by
  apply (shift_local (-1)).comp Int.add_assoc (shift_local 2)
  intro k h₁ h₂
  have hk : k = 1 := le_antisymm h₂ h₁
  simpa only [hk] using h
