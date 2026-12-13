/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.SampledSeekSumTapeSpreadNormalForm
public meta import CSLibExt.Computability.Machines.SampledSeekSumTapeSpreadNormalForm

import Mathlib.Tactic
open SeekSpread Finset

private def middle : Fin 2 → ℤ := ![0,2]
private def ends : Fin 2 → ℤ := ![1,1]
example : move 2 middle ends := by
  have m : Monotone ends := by
    intro a b h; fin_cases a <;> fin_cases b <;> norm_num [ends] at *
  exact ⟨⟨m,by decide⟩,0,1,by decide,by decide⟩
