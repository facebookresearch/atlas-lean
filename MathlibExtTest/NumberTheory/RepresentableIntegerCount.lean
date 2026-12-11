/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepresentableIntegerCount

open MathlibExt.NumberTheory.RepresentableIntegersCountErdosProblem309Wanted

-- The first nontrivial integer can also be represented by 1 + 1/2 + 1/3 + 1/6.
example : 2 ∈ representableIntegers 6 := by
  refine ⟨by decide, {1, 2, 3, 6}, by decide, ?_⟩
  norm_num [Finset.sum_insert]

example : ¬ representableCountLittleO := representableCountLittleO_refuted
