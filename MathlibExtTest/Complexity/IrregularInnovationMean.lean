/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IrregularInnovationMean
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (u v : ℝ) (hu : u∈Set.Ioo (0:ℝ) 1) (hv : v∈Set.Ioo (0:ℝ) 1) (ne : u≠v) :
    ((1-u)/(1+u)+(1-v)/(1+v)) < 2*((1-sqrt (u*v))/(1+sqrt (u*v))) := by
  have r := irregular_innovation_mean (I := Unit) (fun _ => (0:ℝ))
    (by intro i; constructor <;> norm_num)
  obtain ⟨_,le,iff'⟩ := r.2.2.2 u v hu hv
  exact le.lt_of_ne (iff'.not.mpr ne)
