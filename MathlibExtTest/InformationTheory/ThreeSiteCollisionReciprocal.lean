/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeSiteCollisionReciprocal
import Mathlib.Tactic

open InformationTheory Set

-- With endpoint ratio two the half/unit audit misses rivals that a third dose detects.
example : let J:=fun x t : ℝ => (1+(x*t)^2+(2*t^2)^2)/(1+x*t+2*t^2)^2
    ∃ x>0,∃ y>x,J x (1/2)=J y (1/2) ∧ J x 1=J y 1 ∧ J x 2≠J y 2 := by
  intro J; have law:=three_site_collision_reciprocal 2 (1/2) 1 (by norm_num)
  obtain ⟨x,hx,y,hy,l,r⟩:=law.1.mpr (by norm_num)
  exact ⟨x,hx,y,hy,l,r,fun bad => (by norm_num : ¬((2:ℝ)=1/2 ∨ (2:ℝ)=1))
    ((law.2 _ hx _ hy l r 2 (by norm_num)).mp bad)⟩
