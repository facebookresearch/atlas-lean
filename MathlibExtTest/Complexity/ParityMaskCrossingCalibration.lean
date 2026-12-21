/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityMaskCrossingCalibration
import Mathlib.Tactic

-- A mask on two coordinates has four actual atom masses. Both of these
-- tables give matching normalized self repeats for each coordinate and
-- for their intersection, but the mixed repeat separates their reuse rates.
example :
    let read := fun (r a b c d : ℚ) =>
      let p := a+b; let q := a+c
      let self := fun t : ℚ => (r*t+(1-r)*t^2)/t^2-1
      (a+b+c+d,(self p,self q,self a),(r*a+(1-r)*p*q)/(p*q)-1)
    let one := read (1/2) (1/3) (1/3) (1/6) (1/6)
    let two := read (1/4) (1/5) (3/10) (2/15) (11/30)
    one.1=1 ∧ two.1=1 ∧ one.2.1=two.2.1 ∧ one.2.2≠two.2.2 := by norm_num
