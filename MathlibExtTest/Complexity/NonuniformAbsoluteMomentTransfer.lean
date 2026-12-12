/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonuniformAbsoluteMomentTransfer
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : Integrable id μ) :=
  cubic_cdf_absolute_moment_gap μ μ hm hm (e := 0) le_rfl (fun t => by simp)
