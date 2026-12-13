/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RootWeightEntrySplit
import Mathlib.Tactic

open MathlibExt.GameTheory.RootWeightEntrySplit

example : chance (fun _ : Bool => 1) 2=1 / 2 := by norm_num [chance, Fintype.sum_bool]
