/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformBoxGapTransition
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- At the transition the two optimal intervals have loss 2/9. Integrate
-- squared density error separately on each constant segment for an interval
-- entering only a fraction r of the lighter block.
example (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    let h := 1/(2+r)
    (2/3-h)^2+h^2+r*(1/3-h)^2+(1-r)*(1/3)^2=2/9+(1-r)/(3*(2+r)) ∧
      ((2/3-h)^2+h^2+r*(1/3-h)^2+(1-r)*(1/3)^2=2/9 ↔ r=1) := by
  intro h; have den : 0<2+r := by linarith only [hr.1]
  have eq : (2/3-h)^2+h^2+r*(1/3-h)^2+(1-r)*(1/3)^2=2/9+(1-r)/(3*(2+r)) := by
    dsimp only [h]; field_simp; ring
  refine ⟨eq,?_⟩; rw [eq]; constructor
  · intro same; have z : (1-r)/(3*(2+r))=0 := by linarith
    rcases div_eq_zero_iff.mp z with z|z <;> linarith only [z,den]
  · rintro rfl; norm_num
