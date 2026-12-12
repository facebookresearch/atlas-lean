/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoCorrelationStabilityBound
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (two_correlation_stability_bound 5 (a := 0) (b := 1) (by norm_num) (by norm_num)
  (by norm_num)).2.1 1
