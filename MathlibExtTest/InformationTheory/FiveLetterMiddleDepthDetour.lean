/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FiveLetterMiddleDepthDetour
import Mathlib.Tactic

open InformationTheory Set

-- The middle profile can win at seven tenths, between two prescribed switch points.
example : ∃ a b c d e : ℝ,0<e ∧ e<d ∧ d<c ∧ c<b ∧ b<a ∧
    let r := (7/10:ℝ); let mid := a*r+(b+c+d+e)*r^3
    a*r+b*r^2+c*r^3+(d+e)*r^4<mid ∧ (a+b+c)*r^2+(d+e)*r^3<mid := by
  obtain ⟨a,b,c,d,e,pe,ed,dc,cb,ba,_,_,_,middle,_⟩ :=
    (five_letter_middle_depth_detour (3/5) (4/5) (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  exact ⟨a,b,c,d,e,pe,ed,dc,cb,ba,middle (7/10) (by constructor <;> norm_num)⟩
