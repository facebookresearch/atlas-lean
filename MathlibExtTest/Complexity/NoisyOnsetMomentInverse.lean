/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyOnsetMomentInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : ℝ) (F : ℕ → ℝ) (ab : a<b) (pi : 0<F 0) (grow : F 1<F 2)
    (m0 : (1-F 0)*a+F 0*b=3/8) (m1 : (1-F 1)*a+F 1*b=1/2) (m2 : (1-F 2)*a+F 2*b=5/8)
    (c1 : F 0*b^2+(F 1-F 0)*a*b+(1-F 1)*a^2-(3/8)*(1/2)=1/32)
    (c2 : F 0*b^2+(F 2-F 0)*a*b+(1-F 2)*a^2-(3/8)*(5/8)=1/64) :
    a=1/4 ∧ b=3/4 ∧ F 1=1/2 := by
  have z := noisy_onset_moment_inverse a b ab F 0 1 2 (by decide) (by decide) pi grow
  obtain ⟨lo,hi,inv,_⟩ := z; have mid := inv 1
  norm_num at c1 c2
  norm_num [m0,m1,m2,c1,c2] at lo hi mid; exact ⟨lo.symm,hi.symm,mid.symm⟩
