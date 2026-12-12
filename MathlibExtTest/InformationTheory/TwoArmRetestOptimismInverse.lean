/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoArmRetestOptimismInverse
import Mathlib.Tactic

open InformationTheory MeasureTheory Real

-- A wrong-winner frequency of one eighth and mean retest drop one half
-- force both the half-width and arm separation to equal three.
example (s d : ℝ) (sp : 0<s) (dn : 0≤d) (du : d<2*s)
    (a : (∫ u in (d/s)..2,(2-u)/4)=1/8)
    (b : s*(∫ u in (d/s)..2,u*(2-u)/4)=1/2) : s=3 ∧ d=3 := by
  have z := (two_arm_retest_optimism_inverse (1/8) (1/2) (by norm_num) (by norm_num)
    s d).mp ⟨sp,dn,du,a,b⟩
  convert z.2 using 1 <;> norm_num
