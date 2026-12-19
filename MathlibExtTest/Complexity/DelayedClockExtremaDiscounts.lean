/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DelayedClockExtremaDiscounts
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Condition on which of the two independent exponential clocks rings first.
-- Memorylessness leaves one additional waiting time only for the last finish.
-- Multiplication by any onset discount g affects both measurements equally.
example (a b t g : ℝ) (pa : 0<a) (pb : 0<b) (pt : 0<t) (pg : 0<g) :
    let m := g*((a+b)/(a+b+t))
    let h := m*((a/(a+b))*(b/(b+t))+(b/(a+b))*(a/(a+t)))
    ((m/h-1)/t)=( (a+b)*t+(a+b)^2-2*(a*b) )/(a*b*(2*t+a+b)) := by
  intro m h; dsimp only [m,h]; field_simp; ring
