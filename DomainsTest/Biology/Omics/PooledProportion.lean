/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.PooledProportion
import Mathlib.Tactic.NormNum

/-!
# Tests for pooled proportion

Apply the pooled-proportion theorem to unequal positive group sizes and distinct proportions
strictly inside `[0, 1]`.

Source: Penn State, STAT 200 §9.1.2.1, "Pooled Estimate of p",
https://online.stat.psu.edu/stat200/lesson/9/9.1/9.1.2/9.1.2.1.
-/

namespace DomainsTest.Biology.Omics.PooledProportion

example :
    WithLp.ofLp
        (MetaMathlibExt.weightedMean ![(2 : ℝ), (3 : ℝ)]
          (fun i => WithLp.toLp 2 (fun _ : Fin 1 => (![1 / 4, 3 / 4] : Fin 2 → ℝ) i))) 0 =
      (11 : ℝ) / 20 := by
  have h := Domains.Biology.Omics.PooledProportion.pooledProportion_eq 2 3 (1 / 4) (3 / 4)
    (by norm_num) (by norm_num) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  norm_num at h
  exact h

end DomainsTest.Biology.Omics.PooledProportion
