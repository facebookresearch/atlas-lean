/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FiniteSmoothnessDilation
import Mathlib.Tactic

open MathlibExt.GameTheory.FiniteSmoothnessDilation

example : value (fun _ : Unit => 3) (fun _ => 5) 2 4=11 / 2 := by norm_num [value]
