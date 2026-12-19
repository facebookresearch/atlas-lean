/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MixedBatchLikelihoodOrder
import Mathlib.Tactic

open InformationTheory Set

-- With rows (.3,.4) and (.2,.3), every fixed depth favors the diagonal;
-- some two-size mixture instead favors the cross. Remaining mass can be a third label.
example : ∃ n : ℕ,∃ t>0,((3/10:ℝ)+t*(3/10)^(n+1))^2<
    ((2/5)+t*(2/5)^(n+1))*((1/5)+t*(1/5)^(n+1)) := by
  have h := (mixed_batch_likelihood_order (3/10) (2/5) (1/5) (3/10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  simpa only [pow_two] using h
