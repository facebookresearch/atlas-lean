/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LaplaceRepeatabilityScalePair
import Mathlib.Tactic

open Set Real MeasureTheory InformationTheory

-- Mean absolute gap 7/3 and mean square gap 10 recover scales 1 and 2.
example (a b : ℝ) (ap : 0<a) (bp : 0<b) (m : a+b-a*b/(a+b)=7/3)
    (z : a^2+b^2=5) : min a b=1 ∧ max a b=2 := by
  have h := laplace_repeatability_scale_pair (7/3) 5 (by norm_num)
  have e := h.2.2.2.2 a b ⟨ap,bp,(h.2.1 a ap b bp).trans m,z⟩
  have l := e.1; have u := e.2.1
  norm_num [sqrt_div] at l u
  exact ⟨l.symm,u.symm⟩
