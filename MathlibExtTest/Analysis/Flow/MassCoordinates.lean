/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Flow.MassCoordinates

open MassCoordinates Set

example : transform (fun _ _ a ↦ a) (fun x ↦ x + 1) id 1 3 (1 / 2) = 1 / 4 := by
  norm_num [transform]

example : StrictMonoOn (clock (fun x : ℝ ↦ x) 1) (Ioi 0) :=
  strictMonoOn_clock (inferInstance : OrdConnected (Ioi (0 : ℝ))) (by norm_num [mem_Ioi])
    continuousOn_id (fun _ hx ↦ hx)
