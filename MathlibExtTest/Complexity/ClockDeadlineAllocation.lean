/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ClockDeadlineAllocation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (c : Bool → ℝ) (pc : ∀ i, 0 < c i) (lt : c false < c true) :
    ∃ x : Bool → ℝ, (∑ i,c i*x i)=1 ∧ x true < x false ∧
      ∀ y : Bool → ℝ, (∀ i,0≤y i) → (∑ i,c i*y i)≤1 →
        (∏ i,(1-exp (-y i))) ≤ ∏ i,(1-exp (-x i)) := by
  obtain ⟨s,ps,eq,_,opt⟩ := clock_deadline_allocation c pc 1 zero_lt_one
  refine ⟨fun i => log (1+s/c i),eq,?_,fun y hn b => (opt y hn b).1⟩
  have e := div_lt_div_of_pos_left ps (pc false) lt
  apply log_lt_log (by linarith only [div_pos ps (pc true)])
  linarith only [e]
