/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ObservedRowCutoff
import Mathlib.Tactic

open MathlibExt.GameTheory.ObservedRowCutoff

example : gain (fun _ : Unit => 4) (fun _ => 1) 4 1 (1 / 2) (1 / 3) = -1 := by norm_num [gain]
