/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExclusiveSlotEntry
import Mathlib.Tactic

open MathlibExt.GameTheory.ExclusiveSlotEntry

example : Stable (fun _ : Fin 3 => 6) (fun _ => 1 / 3) := by intro i; norm_num
example : Stable (fun _ : Fin 1 => 7) (fun _ => 1) := by intro i; norm_num
