/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuantizerSwitchPairInverse
import Mathlib.Tactic

open InformationTheory Set

-- Ties at one half and three quarters force a one-fifth anchor and a 3/2 spacing ratio squared.
example (a k : ℝ) (ai : a∈Ioo (0:ℝ) 1) (kp : 0<k) :
    let L:=fun t : ℝ => let m:=(1-a)*(1-t); k*a*m/(a+m)
    let R:=fun t : ℝ => let m:=(1-a)*(1-t); let c:=(1-a)*t; c*m/(c+m)
    L (1/2)=R (1/2) → L (3/4)=R (3/4) → a=1/5 ∧ k=3/2 ∧ L (2/3)<R (2/3) := by
  intro L R h j; have law:=(quantizer_switch_pair_inverse (1/2) (3/4) (by norm_num)).2
    a k ⟨ai,kp,h,j⟩
  refine ⟨by convert law.1 using 1; norm_num,by convert law.2.1 using 1; norm_num,?_⟩
  exact ((law.2.2 (2/3) (by constructor <;> norm_num)).1).mpr (by constructor <;> norm_num)
