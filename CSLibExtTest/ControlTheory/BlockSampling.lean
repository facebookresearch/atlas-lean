/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.BlockSampling

open ControlTheory

private def decimal : Cslib.FLTS ℕ ℕ := ⟨fun x digit => 10 * x + digit⟩

-- Two successive two-input blocks must consume 1, 2, 3, and 4 in that order.
example : trajectory (blockSystem decimal 2) 0 (packInputs 2 (fun n => n + 1)) 2 = 1234 := by
  refine (congrFun (trajectory_blockSystem decimal 2 0 (fun n => n + 1)) 2).trans ?_
  change trajectory decimal 0 (fun n => n + 1) 4 = 1234
  simp only [trajectory_succ, trajectory_zero]
  rfl

example : flattenInputs (k := 2) (by decide) (fun n i => 10 * n + i.val) 3 = 11 := rfl

private def noInputs : Cslib.FLTS ℕ Empty := ⟨fun _ e => nomatch e⟩

-- A stream of empty blocks exists even though no fine input stream does.
example : trajectory (blockSystem noInputs 0) 3 (fun _ => Fin.elim0) 100 = 3 :=
  trajectory_blockSystem_zero noInputs 3 (fun _ => Fin.elim0) 100
