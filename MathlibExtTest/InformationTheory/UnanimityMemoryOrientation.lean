/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnanimityMemoryOrientation
import Mathlib.Tactic

open InformationTheory

-- With balanced pair table (.3,.2,.2,.3), the two different 101 masses .08
-- and .10 yield identical readings. These are the only candidates.
example (y : ℝ) : let F := fun z : ℝ => (1/5-z)^2/(3/10)+2*z*(3/10-7/25+z)/(1/5)+
      (7/25-z)^2/(3/10)
    let G := fun z : ℝ => (3/10-1/5+z)^2/(3/10)+(7/25-z)^2/(3/10)
    (F (2/25)=F y ∧ G (2/25)=G y) ↔ y=2/25 ∨ y=1/10 := by
  intro F G
  apply (unanimity_memory_orientation (3/10) (1/5) (3/10) (7/25) (2/25) y
    (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num)).trans
  norm_num; constructor <;> rintro (e|e)
  · exact Or.inl e.symm
  · right; linarith only [e]
  · exact Or.inl e.symm
  · right; linarith only [e]
