/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveAgreementFloor
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example :
    let u : ℝ := 7/12; let v : ℝ := 7/12; let w : ℝ := 2/3; let x : ℝ := 13/24; let y : ℝ := 9/16
    let z := (u*v-w*x)/(u+v-w-x); let A := sqrt ((u-z)*(y-z)/((1-z)*(x-z)))
    let B := (u-z)/((1-z)*A); let C := (w-z)/((1-z)*A); let D := (y-z)/((1-z)*A)
    z=1/2 ∧ A=1/2 ∧ B=1/3 ∧ C=2/3 ∧ D=1/4 ∧ z+(1-z)*B*C=11/18 := by
  intro u v w x y z A B C D; norm_num [u,v,w,x,y,z,A,B,C,D]
