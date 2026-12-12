/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeHighMomentMaximizerMass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Filter
open scoped Topology

example {n : ℕ} (f : BoolCube n → ℝ) (top : IsGreatest (Set.range fun x => |f x|) 1) :
    Tendsto (fun k : ℕ => 𝔼 x,|f x|^k) atTop
      (𝓝 (((univ.filter fun x => |f x|=1).card:ℝ)/(2:ℝ)^n)) := by
  simpa using (cube_high_moment_maximizer_mass f 1 (by norm_num) top).2.1
