/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VolunteerFailureCap
import Mathlib.Tactic

open MathlibExt.GameTheory.VolunteerFailureCap

example : Obeys 2 3 1 (fun k => if k=0 then 1 / 5 else if k=1 then 4 / 5 else 0) := by
  norm_num [Obeys, Finset.sum_range_succ]
