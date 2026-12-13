/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.CyclicEffortSynchrony
import Mathlib.Tactic

open MathlibExt.GameTheory.CyclicEffortSynchrony

example : revise id (fun _ : Unit => 1) (fun _ => 2) (fun _ => 4) ()=2 := by norm_num [revise]
