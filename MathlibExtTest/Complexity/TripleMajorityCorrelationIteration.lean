/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TripleMajorityCorrelationIteration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Filter
open scoped Topology

example : Tendsto (fun d : ℕ => (fun t : ℝ => (3*t+t^3)/4)^[d] (1/2)) atTop (𝓝 0) :=
  (triple_majority_correlation_iteration (1/2) (by norm_num)).2.2.2.2.1 (by norm_num)
