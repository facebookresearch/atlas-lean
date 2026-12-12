/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoalitionMarginalRange
import Mathlib.Tactic

open MathlibExt.GameTheory.CoalitionMarginalRange

example : Fits (fun _ : Unit => 0) (fun _ => 2) (fun _ => 1) (fun _ => 4)
    (fun _ => 2) (fun _ => 2) := by norm_num [Fits, monotone_const, Set.mem_Icc]
