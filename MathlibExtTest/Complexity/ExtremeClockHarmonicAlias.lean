/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExtremeClockHarmonicAlias
import Mathlib.Tactic

-- Enumerate independent survival flags for the two-clock and three-clock
-- designs. The later-completion bit is their disjunction, the earlier bit
-- their conjunction. This verifies the direction of separation for all t.
example (t : ℝ) (pt : 0<t) (tu : t<1) :
    let mass := fun (p : ℝ) (i : Bool) => if i then p else 1-p
    let val := fun (w : ℝ) (p q : Bool) => (if p && q then 1-w else 0)+(if p || q then w else 0)
    let two := fun a b w => ∑ i : Bool, ∑ j : Bool,mass a i*mass b j*val w i j
    let three := fun a b c (w : ℝ) => ∑ i : Bool, ∑ j : Bool, ∑ k : Bool,
      mass a i*mass b j*mass c k*((if i && j && k then 1-w else 0)+(if i || j || k then w else 0))
    two t (t^2) (1/2)=two t t (1/4) ∧ three t t t (1/4)<three t t (t^2) (1/2) := by
  simp; constructor
  · ring
  · nlinarith only [mul_pos (mul_pos pt (sub_pos.mpr tu))
      (show 0<1+4*t*(1-t) by nlinarith only [mul_pos pt (sub_pos.mpr tu)])]
