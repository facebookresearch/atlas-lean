/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CriticalMixtureWeightDecay
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter
open scoped Topology

example :
    let L := fun i : Bool => if i then (3/2:ℝ) else 1/2
    let T := fun t : ℝ => ∑ i : Bool,(1/2:ℝ)*(t*L i/(1+t*(L i-1)))
    Tendsto (fun n : ℕ => (n:ℝ)*T^[n] (1/3)) atTop (𝓝 4) := by
  intro L T; have h := (critical_mixture_weight_decay (fun _ : Bool => 1/2) L
    (by simp) (fun i => by cases i <;> norm_num [L]) (by norm_num) (by norm_num [L])
    true (by norm_num [L]) (1/3) (by constructor <;> norm_num)).2.2
  convert h using 1; norm_num [L]
