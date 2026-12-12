/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GeometricRoundingLossBalance
import Mathlib.Tactic

open MeasureTheory Real InformationTheory

-- On one grid cell [1,4], using the geometric midpoint pays a strictly
-- positive squared relative error penalty compared with the arithmetic midpoint.
example : let M := fun (c : ℝ) (j : ℕ) => ((∫ u in (0:ℝ)..log c,exp (-(j:ℝ)*u))+
      (4:ℝ)^j*(∫ u in log c..log 4,exp (-(j:ℝ)*u)))/log 4
    let R := fun c => M c 2-2*M c 1+1
    R 2-R (5/2)=(3:ℝ)/(40*log 4) := by
  intro M R
  have z := ((geometric_rounding_loss_balance 4 (by norm_num)).2 2
    (by constructor <;> norm_num)).2.2.2.1
  change R 2-R ((1+4)/2)=_ at z
  convert z using 1 <;> norm_num; ring
