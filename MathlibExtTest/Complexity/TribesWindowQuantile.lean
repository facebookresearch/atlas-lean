/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TribesWindowQuantile
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

open Filter Real
open scoped Topology

example : Tendsto (fun j : ℕ => (1-(1-(1/2 : ℝ)^(j+1))^(2^(j+1) : ℕ))) atTop
    (𝓝 (1-exp (-1))) := by
  have h := (tribes_window_quantile.1 0).2
  simpa using h
