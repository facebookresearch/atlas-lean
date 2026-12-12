/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ElasticProcurementCutoff
import Mathlib.Tactic

open MathlibExt.GameTheory.ElasticProcurementCutoff

example : surplus (fun _ => 5) (fun i => (i : ℝ)) 2=9 := by
  norm_num [surplus, Finset.sum_range_succ]
