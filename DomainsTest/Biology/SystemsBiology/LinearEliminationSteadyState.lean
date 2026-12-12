/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.LinearEliminationSteadyState

open SystemsBiology.LinearElimination

-- The nonnegative full fiber exists, while its strictly positive part is empty.
example : splitNetwork.massActionField (fun _ => 1) ![0,0,1] = 0 :=
  (arbitraryPartition_counterexample.2.2.2 0 0).2 ⟨rfl, rfl⟩

example (a b : ℝ) (ha : 0 < a) : splitNetwork.massActionField (fun _ => 1) ![a,b,1] ≠ 0 :=
  fun h => ha.ne' ((arbitraryPartition_counterexample.2.2.2 a b).1 h).1
