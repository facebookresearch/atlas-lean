/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape
import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Domains.Biology.Ecology.LotkaCharacteristicRoot
open Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape

namespace DomainsTest.Biology.Ecology.LotkaCharacteristicEquationCharFunShape

open Filter MeasureTheory Real Set

-- The exponential weight cancels at rate 1, not at rate 0.
private noncomputable def maternity : ℝ → ℝ := (Icc 1 2).indicator exp

private theorem tilt_integrable (r : ℝ) :
    IntegrableOn (fun a : ℝ => exp (-(r * a)) * exp a) (Icc 1 2) :=
  (((continuous_const.mul continuous_id).neg.rexp).mul continuous_exp).integrableOn_Icc

private theorem maternity_isNetMaternity : IsNetMaternity maternity := by
  apply IsNetMaternity.mk (continuous_exp.measurable.indicator measurableSet_Icc)
  · intro a
    by_cases ha : a ∈ Icc (1 : ℝ) 2 <;> simp [ha, (exp_pos a).le]
  · intro a ha
    have hn : a ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt (by linarith : a < 1)) h.1
    simp [hn]
  · refine ⟨2, fun a ha => ?_⟩
    have hn : a ∉ Icc (1 : ℝ) 2 := fun h => (not_le_of_gt ha) h.2
    simp [hn]
  · intro h
    rw [Filter.EventuallyEq, ae_iff] at h
    change volume {a : ℝ | maternity a ≠ 0} = 0 at h
    have hz : volume (Icc (1 : ℝ) 2) = 0 := measure_mono_null (fun a ha => by
      change maternity a ≠ 0
      simp [maternity, ha]) h
    norm_num [Real.volume_Icc] at hz
  · intro r
    refine ((tilt_integrable r).integrable_indicator measurableSet_Icc).congr
      (ae_of_all volume fun a => ?_)
    by_cases ha : a ∈ Icc (1 : ℝ) 2 <;> simp [ha]

-- Continuity at a point from the shape theorem.
example : ContinuousAt (charFun maternity) 1 :=
  (charFun_shape maternity_isNetMaternity).1.continuousAt

-- Strict decrease on a concrete pair of rates.
example : charFun maternity 1 < charFun maternity 0 :=
  (charFun_shape maternity_isNetMaternity).2.1 zero_lt_one

-- The characteristic function reaches 5 somewhere.
example : ∃ s, (5 : ℝ) ≤ charFun maternity s :=
  ((charFun_shape maternity_isNetMaternity).2.2.1.eventually_ge_atTop 5).exists

-- The characteristic function drops below one half somewhere.
example : ∃ s, charFun maternity s < (1 : ℝ) / 2 :=
  ((charFun_shape maternity_isNetMaternity).2.2.2.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists

end DomainsTest.Biology.Ecology.LotkaCharacteristicEquationCharFunShape
