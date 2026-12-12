/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AutoregressivePathInformation

open InformationTheory Real MeasureTheory ProbabilityTheory

-- Two transitions from zero contain one unit of slope information at any slope.
example (a b : ℝ) := by
  have h := (autoregressive_path_information 2 a).1 b
  norm_num [Finset.sum_range_succ] at h
  exact h
