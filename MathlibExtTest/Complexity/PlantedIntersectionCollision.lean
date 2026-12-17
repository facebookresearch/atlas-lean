/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PlantedIntersectionCollision

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- With retention probability one, resampling is uniform on the complete block.
example {m : ℕ} (hm : 0 < m) :
    ((∑ v : Fin m, ∑ Q : Finset (Fin m),
      (if v ∈ Q then (1:ℝ)^(Q.card-1) * (1-1:ℝ)^(m-Q.card) else 0) / Q.card) / m) = 1/m := by
  simpa [hm.ne'] using (planted_intersection_collision hm (p := 1) zero_lt_one le_rfl).1
