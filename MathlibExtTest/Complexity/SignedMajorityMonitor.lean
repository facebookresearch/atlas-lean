/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedMajorityMonitor
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example :
    let h : ℝ := 3/4; let i : ℝ := 13/20; let j : ℝ := 9/20; let k : ℝ := 1/4
    let A := (h-i+j+k)/2; let B := (h+i-j+k)/2; let C := (h+i+j-k)/2; let T := (-h+i+j+k)/2
    let D := sqrt (A*B*C/T)
    D=4/5 ∧ A/D=1/2 ∧ B/D=3/4 ∧ C/D=1 := by
  intro h i j k A B C T D; norm_num [A,B,C,T,D,h,i,j,k]
