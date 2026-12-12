/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeCoinParityScale
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s : ℝ) :
    (∃ a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ a*b+a*c+b*c=9 ∧
      a*b*c/(a+b+c)=2/3 ∧ (a+b+c)^2=s) ↔ s∈Set.Icc (243/8:ℝ) 36 := by
  have h := (three_coin_parity_scale 9 (2/3) (by norm_num) (by norm_num)).2.2
  have z := Set.ext_iff.mp h s; convert z using 2; norm_num

example : ∃ a b c : ℝ,0<a ∧ 0<b ∧ 0<c ∧ a*b+a*c+b*c=9 ∧
    a*b*c/(a+b+c)=2/3 ∧ (a+b+c)^2=36 := by
  exact ⟨1,1,4,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
