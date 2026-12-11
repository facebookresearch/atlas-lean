/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RareGaussianThresholdProfile
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Set Filter Real in
open scoped Topology in
example (t : ℝ → ℝ) (h : ∀ a ∈ Ioo (0 : ℝ) 1, (∫ x in Ioi (t a), gaussianPDFReal 0 1 x) = a) :=
  rare_gaussian_threshold_profile t (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num)) h)
