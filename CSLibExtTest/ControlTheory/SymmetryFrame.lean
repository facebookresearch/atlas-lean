/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.SymmetryFrame
import Mathlib.GroupTheory.Perm.Basic

namespace ControlTheory

private abbrev P := Equiv.Perm (Fin 3)

private def shift01 : P := Equiv.swap 0 1
private def shift12 : P := Equiv.swap 1 2
private def deltas (n : ℕ) : P := if n = 0 then shift01 else shift12

-- The later increment acts on the left. Reversing the order sends 0 to 1 instead.
example : frameFromIncrements (1 : P) deltas 2 0 = 2 := by
  decide

private def copyPerm : Cslib.FLTS P P := ⟨fun _ u ↦ u⟩
private theorem copyPerm_equivariant : StepEquivariant P copyPerm := fun _ _ _ ↦ rfl

-- The plant copies the current input, then the increment acts on the result.
example : relativeSymmetryRun copyPerm (fun _ ↦ shift01) 1 (fun _ ↦ shift12) 1 2 = 0 := by
  decide

private def frames (n : ℕ) : P := if n = 0 then shift12 else shift01

example : relativeSymmetryRun copyPerm (fun n ↦ frames (n + 1) * (frames n)⁻¹)
    (frames 0 • (1 : P)) (fun n ↦ frames n • shift12) 1 2 = 0 := by
  rw [relativeSymmetryRun_eq_framed_trajectory copyPerm copyPerm_equivariant]
  change (frames 1 • trajectory copyPerm 1 (fun _ ↦ shift12) (0 + 1)) 2 = 0
  rw [trajectory_succ]
  decide

end ControlTheory
