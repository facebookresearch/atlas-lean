/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepeatedHazardDeceleration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- With these three unnormalized prior weights, sampling the survival tilt
-- at z=256^j (z=exp(age)) gives two steep points separated by a flat one.
example :
    let var := fun z : ℚ =>
      let u := z/256; let v := z^2/256^4; let d := 1+u+v
      (u+4*v)/d-((u+2*v)/d)^2
    var 1<1/16 ∧ 1/8<var 256 ∧ var (256^2)<1/16 ∧ 1/8<var (256^3) ∧ var (256^4)<1/16 := by
  norm_num
