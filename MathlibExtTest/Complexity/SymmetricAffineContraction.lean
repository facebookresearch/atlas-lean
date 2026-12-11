/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SymmetricAffineContraction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory in
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (mem : MemLp (fun x : ℝ => x) (ENNReal.ofReal (7/2)) μ) (unit : (∫ x, x^2 ∂μ) = 1) :=
  symmetric_affine_contraction μ h (7/2) (by norm_num) mem unit 1 2
