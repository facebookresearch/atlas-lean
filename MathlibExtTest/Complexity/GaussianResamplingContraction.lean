/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianResamplingContraction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory in
example (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : MemLp f ⊤ (stdGaussian _)) :=
  gaussian_resampling_contraction 2 ⟨-(1/2), by constructor <;> norm_num⟩ ⊤ le_top f hf
