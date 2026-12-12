/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TestingFrontierLogSlopes

open InformationTheory Real Finset

-- With equal p-masses, q=(1/4,3/4) gives slopes one half and three halves.
example := (testing_frontier_log_slopes 2 (fun _ => (1 : ℝ) / 2)
  (fun i => if i = 0 then (1 : ℝ) / 4 else 3 / 4) (by intros; norm_num)
  (by intros; split <;> norm_num) (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  (by intro i j ij j2; interval_cases j <;> interval_cases i <;> norm_num)).2.2
