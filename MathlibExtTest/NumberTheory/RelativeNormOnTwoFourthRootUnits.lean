/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RelativeNormOnTwoFourthRootUnits

open MetaMathlibExt

example : let S := Zsqrtd 2; let O := QuadraticAlgebra S Zsqrtd.sqrtd 0
    ∃ (c : Sˣ) (u v : Oˣ), c.val=1+Zsqrtd.sqrtd ∧
      (Subgroup.closure ({-1,u,v}:Set Oˣ)).map (Units.map QuadraticAlgebra.norm)=
        Subgroup.zpowers (-c) := by
  obtain ⟨c,u,v,_,_,C,_,_,_,_,_,_,_,_,_,_,H,_⟩ :=
    the_relative_norm_on_one_plus_the_fourth_root_of_two_and_one_plus_its_square
  exact ⟨c,u,v,C,H⟩
