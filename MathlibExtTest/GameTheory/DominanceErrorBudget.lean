/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DominanceErrorBudget
import Mathlib.Tactic

open MathlibExt.GameTheory.DominanceErrorBudget

example : Replaces (fun (_ : Unit) (_ : Unit) => (2 : ℝ)) (fun _ _ => 1)
    (fun (_ : Unit) (_ : Unit) => 1) (fun _ => 1) := by intro i; norm_num
