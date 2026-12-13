/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TipPoolEqualizingShare
import Mathlib.Tactic

open MathlibExt.GameTheory.TipPoolEqualizingShare

example : net (fun _ : Fin 2 => 1) (fun _ => 0) 1 0=1 / 2 := by norm_num [net, Fin.sum_univ_two]
