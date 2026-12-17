/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CauchyTwinPeakInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- An actual 4:3 location/width pair has peaks at ±√15 and contrast 25/16.
open Real in
example :
    let f := fun t : ℝ => (1/((t-4)^2+9)+1/((t+4)^2+9))/2
    f 0=1/25 ∧ f (sqrt 15)=1/16 ∧ f (-sqrt 15)=1/16 ∧ f (sqrt 15)/f 0=25/16 := by
  intro f; have s := sq_sqrt (by norm_num : (0:ℝ)≤15)
  have peak (x : ℝ) (h : x^2=15) : f x=1/16 := by
    dsimp only [f]; have a : 0<(x-4)^2+9 := by positivity
    have b : 0<(x+4)^2+9 := by positivity
    field_simp; nlinarith only [h,congrArg (fun u : ℝ => u^2) h]
  have base : f 0=1/25 := by norm_num [f]
  exact ⟨base,peak _ s,peak _ (by simpa only [neg_sq] using s),by rw [peak _ s,base]; norm_num⟩
