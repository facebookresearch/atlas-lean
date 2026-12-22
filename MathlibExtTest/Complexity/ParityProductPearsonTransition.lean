/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityProductPearsonTransition
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Evaluate the Pearson objective on all eight signs, from densities, not from L.
-- All one- and two-sign moments of the target are fair; the fair product still loses.
example :
    let E := fun f : ℚ → ℚ => (f 1+f (-1))/2
    let target := fun x y z : ℚ => 1+(9/10)*x*y*z
    let risk := fun a : ℚ => E fun x => E fun y => E fun z =>
      ((1+a*x)*(1+a*y)*(1+a*z))^2/target x y z-1
    (E fun x => E fun y => E fun z => target x y z*x*y)=0 ∧ risk (4/5)<risk 0 := by
  intro E target risk; norm_num [E,target,risk]
