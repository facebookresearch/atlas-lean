/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoCohortReaderCovarianceInverse
import Mathlib.Tactic

open InformationTheory Real

-- Equal covariances need not imply equal prevalences. These moments force 1/4 and 3/4.
example (a b g h u v : ℝ)
    (legal : 0≤a ∧ 0≤b ∧ 0<g ∧ 0<h ∧ a+g≤1 ∧ b+h≤1 ∧ 0<u ∧ u<v ∧ v<1)
    (fit : a+g*u=3/10 ∧ b+h*u=3/10 ∧ g*(v-u)=2/5 ∧ h*(v-u)=1/5 ∧
      g*h*u*(1-u)=3/50 ∧ g*h*v*(1-v)=3/50) :
    a=1/10 ∧ b=1/5 ∧ g=4/5 ∧ h=2/5 ∧ u=1/4 ∧ v=3/4 := by
  have z := ((two_cohort_reader_covariance_inverse (3/10) (3/10) (2/5) (1/5) (3/50) (3/50)
    (by norm_num) (by norm_num) (by norm_num)).2 a b g h u v).mp ⟨legal,fit⟩
  convert z.2 using 1 <;> norm_num
