/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshTwoLevelDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Recover the two Walsh features directly by averaging the noise-response polynomial
-- of a biased sign and an independent pair. Contrast the optimal and equally spaced plans.
example (r : ℝ) :
    let E := fun f : ℝ → ℝ => ((1+r)*f 1+(1-r)*f (-1))/2
    let u := E id; let v := E fun a => E fun b => a*b
    let D := fun x y : ℝ => ((x^2+y^2)/2)*((x^4+y^4)/2)-((x^3+y^3)/2)^2
    u=r ∧ v=r^2 ∧ D (1/2) 1=1/64 ∧ D (1/3) 1<1/64 := by
  intro E u v D; norm_num [E,u,v,D]; constructor <;> ring
