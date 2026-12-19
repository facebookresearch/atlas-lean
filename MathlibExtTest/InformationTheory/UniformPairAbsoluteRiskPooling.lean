/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformPairAbsoluteRiskPooling
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- Half-widths 3 and 13 give wider-reading weight 1/14 and absolute risk 13/9.
example : let J := fun A B : ℝ => (∫ x in (-1:ℝ)..1,A^2+(B*x)^2)/(4*A)
    let w := (1/14:ℝ)
    J (max (3*(1-w)) (13*w)) (min (3*(1-w)) (13*w))=13/9 := by
  intro J w
  have h := (uniform_pair_absolute_risk_pooling 3 13 (by norm_num) (by norm_num)).2.2.1
  convert h using 1 <;> norm_num [Real.sqrt_eq_iff_eq_sq,J,w]
