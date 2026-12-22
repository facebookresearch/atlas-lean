/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StablePairRemoval
import Mathlib.Tactic

open MathlibExt.GameTheory.StablePairRemoval

example : Stable (fun i j : Bool => if i=j then 0 else 1) (fun i j => if i=j then 0 else 1)
    {true} := by intro i h j k; cases i <;> cases j <;> simp_all
