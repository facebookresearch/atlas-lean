/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StationarySumBitCovariance
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℝ) (hq : q∈Set.Ioo (0:ℝ) 1) :
    let p := (1/2:ℝ); let a := p*q; let b := (1-p)*(1-q); let d := p*(1-q)+(1-p)*q
    let r := a/(a+b); let W := fun l : List Bool => l.foldr (fun x (f : Bool → ℝ) c =>
      if x=c then a*f true+b*f false else d*f c) (fun _ => 1)
    (1-r)*W [true,false,true] false+r*W [true,false,true] true=1/8 := by
  intro p a b d r W
  obtain ⟨_,_,zero,all⟩ := stationary_sum_bit_covariance (1/2) q (by constructor <;> norm_num) hq
  have h := all.mp (zero.mpr (Or.inl rfl)) [true,false,true]
  convert h using 1; norm_num
