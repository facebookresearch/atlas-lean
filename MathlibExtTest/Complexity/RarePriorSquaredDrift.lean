/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RarePriorSquaredDrift
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p x : Bool → ℝ) (nn : ∀ i,0≤p i) (unit : (∑ i,p i)=1)
    (hx : ∀ i,x i∈Set.Icc 0 1) (mean : (∑ i,p i*x i)=1/8) :
    (∑ i,p i*((1+(4/5:ℝ))*x i/(1+(4/5)*x i)-x i)^2)≤1/128 := by
  obtain ⟨a,_,_,uniq,best⟩ := rare_prior_squared_drift (4/5) (by norm_num)
  have eq := (uniq (1/4) (by constructor <;> norm_num)).mp (by norm_num)
  rw [←eq] at best
  have z := ((best (1/8) (by constructor <;> norm_num)).2 p x nn unit hx mean).1
  norm_num at z ⊢; exact z
