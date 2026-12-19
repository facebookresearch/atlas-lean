/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedResetMajorityFold
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A physical reset of mean 1/9 at retention 3/4 gives the critical field 1/36.
example (x : ℝ) :
    let E := fun f : ℝ → ℝ => ((1+x)*f 1+(1-x)*f (-1))/2
    let M := E fun a => E fun b => E fun c => if 0<a+b+c then 1 else -1
    (3/4)*M+(1-3/4)*(1/9)-x= -(3/8)*(x+1/3)^2*(x-2/3) := by
  intro E M; norm_num [M,E]; ring
