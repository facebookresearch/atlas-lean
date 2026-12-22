/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RepeatDrawRecusal
import Mathlib.Tactic

open MathlibExt.GameTheory.RepeatDrawRecusal

example : reading (fun _ : Fin 2 => 1 / 2) 1 (fun _ => 0) 0 2=1 / 4 := by norm_num [reading]
