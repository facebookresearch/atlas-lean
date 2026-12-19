/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalkClockTwoMassInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let pos := fun (S : Finset ℕ) (j : ℕ) => (j:ℤ)-2*(S ∩ range j).card
    let U := fun (t : ℕ) (p : ℝ) => ∑ S∈(range t).powerset with
      pos S t=3 ∧ ∀ j<t, |pos S j|<3, p^(t-S.card)*(1-p)^S.card
    U 5 (1/2) = 3/32 := by
  intro pos U
  have h := walk_clock_two_mass_inverse 3 (by decide) (1/2) (by constructor <;> norm_num)
  have e := h.2.2.1; rw [h.2.1] at e
  change U 5 (1/2)+U 5 (1-1/2)=(3:ℝ)*(1/2)*(1-1/2)*((1/2)^3+(1-1/2)^3) at e
  rw [show 1-(1/2:ℝ)=1/2 by norm_num] at e; linarith only [e]
