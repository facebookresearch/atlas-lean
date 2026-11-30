/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.KeyfitzEntropy.Constant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter MeasureTheory Set
open Domains.Biology.Ecology.KeyfitzEntropy
open WantedExt.Biology.Ecology.KeyfitzEntropyWanted
open scoped Topology

-- At mortality rate 2 the baseline expectancy is 1/2.
example : lifeExpectancy (survival (fun _ => 2)) = 1 / 2 := by
  rw [lifeExpectancy_survival_const (by norm_num : (0 : ℝ) < 2)]
  norm_num

-- Differentiate the reciprocal explicitly, independently of the entropy formula.
private theorem constant_rate_derivative :
    HasDerivAt (fun δ => lifeExpectancy (survival (fun _ => (1 + δ) * 2))) (-(1 / 2)) 0 := by
  have hlin : HasDerivAt (fun δ : ℝ => (1 + δ) * 2) 2 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const 2
  have h : HasDerivAt (fun δ : ℝ => ((1 + δ) * 2)⁻¹) (-(1 / 2)) 0 := by
    convert hlin.inv (by norm_num) using 1
    norm_num
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with δ hδ
  exact lifeExpectancy_survival_const (mul_pos (by linarith [mem_Ioi.mp hδ]) (by norm_num))

-- The public sensitivity formula agrees with the independent derivative at rate 2.
example : -(keyfitzEntropy (survival (fun _ => 2)) * lifeExpectancy (survival (fun _ => 2))) =
    -(1 / 2) := by
  have h := hasDerivAt_lifeExpectancy_proportional (μ := fun _ => (2 : ℝ))
    (fun _ _ => intervalIntegrable_const) (fun _ _ => by norm_num)
    ⟨2, by norm_num, 0, fun _ _ => le_rfl⟩
  exact h.unique constant_rate_derivative
