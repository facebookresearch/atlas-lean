/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WeightedQuadrantCurvature
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (weighted_quadrant_curvature (r := 1/2) (u := 1/2) (v := 1/2)
  ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩).1
