/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FisherDefectMixture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open InformationTheory Real Filter
open scoped Topology

-- A Bernoulli sin-squared family has one newly appearing cell with right amplitude slope one.
example := fisher_defect_mixture (fun t (b : Bool) => if b then sin t else cos t)
  (fun b : Bool => if b then 1 else 0) (by
    intro b; cases b
    · simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hasDerivAt_cos 0).tendsto_slope_zero_right
    · simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using (hasDerivAt_sin 0).tendsto_slope_zero_right)
  (e := 1/4) (by constructor <;> norm_num)
