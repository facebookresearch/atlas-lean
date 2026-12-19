/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PearsonMarginFaceTransition
import Mathlib.Tactic

open InformationTheory

-- Under a uniform reference, raising both margins to 9/10 clips the signed
-- optimum 13/20 to 4/5, at an additional Pearson cost of 9/25.
example : let p := (9/10:ℝ); let a := (1/4:ℝ)
    let Q := fun x : ℝ => (x-a)^2/a+(p-x-a)^2/a+(p-x-a)^2/a+(1-p-p+x-a)^2/a
    Q (4/5)-Q (13/20)=9/25 := by
  intro p a Q
  have h := (pearson_margin_face_transition a a a a p p (by norm_num [a]) (by norm_num [a])
    (by norm_num [a]) (by norm_num [a]) (by norm_num [a]) (by constructor <;> norm_num [p])
    (by constructor <;> norm_num [p])).2.2.2.2.1
  convert h using 1 <;> norm_num [p,a,Q]
