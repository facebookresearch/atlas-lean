/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SwappedPhasePairInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    ∃ a b t : ℝ, a∈Set.Ioo (0:ℝ) 1 ∧ b∈Set.Ioo (0:ℝ) 1 ∧ a<b ∧ t∈Set.Ioo (0:ℝ) 1 ∧
      (1/3)=t*a+(1-t)*b ∧ (2/3)=t*b+(1-t)*a ∧ (1/8)=t*a*b+(1-t)*b*a := by
  have z := swapped_phase_pair_inverse (1/3) (2/3) (1/8)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact z.1.mpr (by norm_num)
