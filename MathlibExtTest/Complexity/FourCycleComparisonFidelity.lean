/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourCycleComparisonFidelity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Marginalize the orientation flip rather than starting from a signed contrast.
example :
    let report := fun (g a b : ℚ) => let t := (1+g)/2
      2*(t*a/(a+b)+(1-t)*b/(a+b))-1
    let w := report (3/4) 1 2; let x := report (3/4) 2 3
    let y := report (3/4) 3 5; let z := report (3/4) 5 1
    w+x+y+z≠0 ∧ -(w*x*y+w*x*z+w*y*z+x*y*z)/(w+x+y+z)=(3/4)^2 ∧
      (let row := fun (g a b c : ℚ) => (report g 1 a,report g a b,report g b c,report g c 1)
       row (1/2) (2/3) (2/7) (3/7)=row (3/4) (13/17) ((13/17)*(11/19)) (11/19)) := by
  intro report w x y z; norm_num [report,w,x,y,z]
