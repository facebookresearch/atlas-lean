/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeCohortSkewEndpoints
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let p := (![1/4,1/2,3/4] : Fin 3 → ℚ); let e := (![1,4,2] : Fin 3 → ℚ)
    let E := fun j (f : ℚ → ℚ) => ((1-p j)*(f (-1+e j)+f (-1-e j))+
      p j*(f (3+e j)+f (3-e j)))/2
    let m := fun j => E j id; let c := fun j => E j fun x => (x-m j)^3
    let Y := fun j => c j-2*(m j)^3
    let s := fun i j => (Y i-Y j)/(m i-m j)
    let S := (s 0 1-s 1 2)/(3*(m 2-m 0))
    S=2 ∧ (s 0 1+3*S*(m 0+m 1)-S^2)/2= -3 ∧ c 0=6 ∧ c 1=0 ∧ c 2= -6 := by
  intro p e E m c Y s S; norm_num [p,e,E,m,c,Y,s,S]
