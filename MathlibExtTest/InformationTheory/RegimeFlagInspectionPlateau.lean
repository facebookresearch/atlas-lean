/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RegimeFlagInspectionPlateau
import Mathlib.Tactic

open InformationTheory Set

-- The same three-fifths-accurate flag is worthless at one prior and helpful at another.
example : let a:= (1/5:ℝ); let b:= (3/4:ℝ)
    let best:=fun u v : ℝ=>let p:=(1-a)*u+a*v; let q:=a*u+(1-a)*v
      let A:=a*(1-a)*(u+v)
      max (max (b*p) A+max ((1-b)*q) A)
        (max (max (b*q) A+max ((1-b)*p) A) (max p q))
    let gain:=fun w z : ℝ=>best (w*z) ((1-w)*(1-z))+best (w*(1-z)) ((1-w)*z)-best w (1-w)
    gain (3/5) (3/5)=0 ∧ 0<gain (2/3) (3/5) := by
  intro a b best gain
  have law:=(regime_flag_inspection_plateau a b (by constructor <;> norm_num [a])
    (by constructor <;> norm_num [a,b])).2.2
  have x:=(law (3/5) (by constructor <;> norm_num) (by norm_num [a,b])).2.2
    (3/5) (by constructor <;> norm_num)
  have y:=(law (2/3) (by constructor <;> norm_num) (by norm_num [a,b])).2.2
    (3/5) (by constructor <;> norm_num)
  exact ⟨sub_eq_zero.mpr (x.2.mpr (by norm_num [a,b])),
    sub_pos.mpr (lt_of_le_of_ne y.1 (Ne.symm (mt y.2.mp (by norm_num [a,b]))))⟩
