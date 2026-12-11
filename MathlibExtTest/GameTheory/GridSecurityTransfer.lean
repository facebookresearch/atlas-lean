/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GridSecurityTransfer
import Mathlib.Tactic

open MathlibExt.GameTheory.GridSecurityTransfer

example : ∃ A : Fin 3 → Fin 3 → ℝ, A 0 0 = 0 ∧ IsGreatest (Set.range (fun i => A i 0)) 3 ∧
    IsLeast (Set.range (A 0)) (-2) := sharp 3 2 (by norm_num) (by norm_num)
