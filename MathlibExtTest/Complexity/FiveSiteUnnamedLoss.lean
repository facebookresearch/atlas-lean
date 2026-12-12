/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiveSiteUnnamedLoss
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (bc : b < c) (pd : 0 < d) :
    let L := fun x : ℝ => |x-(-a-b)|+|x-(-b)|+|x|+|x-c|+|x-(c+d)|
    let sort := fun x X y Y : ℝ => if X<y then (x,X,y,Y) else (x,y,min X Y,max X Y)
    (L 0=26/3 ∧ sort (L (-b)-26/3) (L (-a-b)-26/3) (L c-26/3) (L (c+d)-26/3)=(1,2,4,7)) ↔
      b=1 ∧ c=2 ∧ ((a=1 ∧ d=5/3) ∨ (a=2 ∧ d=2/3)) := by
  intro L sort
  have h := five_site_unnamed_loss a b c d (26/3) 1 2 4 7 pa pb bc pd
    (by norm_num) (by norm_num)
  apply h.trans; norm_num; intro _ _; constructor
  · rintro (⟨e,f⟩|⟨e,f⟩)
    · exact Or.inl ⟨e,by linarith only [f]⟩
    · exact Or.inr ⟨by linarith only [e],by linarith only [f]⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
