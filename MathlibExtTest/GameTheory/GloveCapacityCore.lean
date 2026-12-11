/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GloveCapacityCore
import Mathlib.Tactic

open MathlibExt.GameTheory.GloveCapacityCore

example : InCore 2 2 (fun _ : Fin 3 => 0) :=
  ((core_regimes ..).1 (by decide)).2 ⟨by norm_num, fun _ => rfl⟩
example : InCore 3 1 (fun _ : Fin 2 => 1 / 2) := by
  apply ((core_regimes ..).2 (by decide)).2
  norm_num [Fin.sum_univ_two, Set.mem_Icc]
