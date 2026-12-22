/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SplitProjectMatch
import Mathlib.Tactic

open MathlibExt.GameTheory.SplitProjectMatch

example : entitlement (fun _ : Fin 2 => 3) = 18 := by norm_num [entitlement, Fin.sum_univ_succ]
