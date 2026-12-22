/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RevisionPoolingFrontier
import Mathlib.Tactic

open MathlibExt.GameTheory.RevisionPoolingFrontier

example : loss 1 (fun _ => 1) (fun _ => 0) 1 2=2 := by norm_num [loss, Finset.sum_range_succ]
