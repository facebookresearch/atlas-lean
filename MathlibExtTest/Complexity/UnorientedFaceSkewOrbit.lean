/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnorientedFaceSkewOrbit
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let E := fun h : ℚ → ℚ => (h 1+h (-1))/2
    let readings := fun a b c d : ℚ =>
      let f := fun x y z => a*y*z+b*x*z+c*x*y+d*x*y*z
      let x := fun u => E fun j => E fun k => (f u j k)^2
      let y := fun u => E fun i => E fun k => (f i u k)^2
      let z := fun u => E fun i => E fun j => (f i j u)^2
      (|x 1-x (-1)|,|y 1-y (-1)|,|z 1-z (-1)|,E x,E fun i => E fun j => E fun k => (f i j k)^3)
    readings (-1) 2 2 1=(4,8,8,10,-24) ∧ readings (-1/3) (2/3) (2/3) 3=(4,8,8,10,-8/9) := by
  intro E readings; norm_num [readings,E]
