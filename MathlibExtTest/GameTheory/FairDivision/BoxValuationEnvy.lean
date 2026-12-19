/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.BoxValuationEnvy
import Mathlib.Tactic

open MathlibExt.GameTheory.BoxValuationEnvy

example : Possible (fun _ : Bool => 0) (fun _ => 1 / 2) (3 / 5) := by
  refine ⟨fun _ => 3 / 10, fun i => ?_, ?_⟩ <;> norm_num [Set.mem_Icc]
