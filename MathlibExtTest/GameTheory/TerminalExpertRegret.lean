/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TerminalExpertRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.TerminalExpertRegret

example : Bounds (fun _ : Fin 2 => 0) (fun _ => 1 / 2) (1 / 2) := by
  apply (tests _ _ (by intro i; norm_num) (by norm_num) _).2; intro i; norm_num
