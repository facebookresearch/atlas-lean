/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CauchyEndpointHeightFibers
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (m s : ℝ) :
    (0<s ∧ s/((0-m)^2+s^2)=1 ∧ s/((1-m)^2+s^2)=1/2) ↔
      (m=2/5 ∧ s=1/5) ∨ (m=0 ∧ s=1) := by
  have h := ((cauchy_endpoint_height_fibers 1 (1/2) (by norm_num) (by norm_num)).2
    (by norm_num)).1 m s
  convert h using 2 <;> norm_num
