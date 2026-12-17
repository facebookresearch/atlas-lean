/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.EventSedimentLoad
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-!
# Regression checks for the event sediment load

A constant concentration and discharge over a one-second event give their product.
-/

open MeasureTheory Set WantedExt.EarthScience

-- The load is the stated integral by definition.
example (a b : ℝ) (hab : a < b) (Q C : ℝ → ℝ)
    (hQ_meas : AEMeasurable Q (volume.restrict (Icc a b)))
    (hC_meas : AEMeasurable C (volume.restrict (Icc a b)))
    (hQ_nonneg : ∀ t ∈ Icc a b, 0 ≤ Q t) (hC_nonneg : ∀ t ∈ Icc a b, 0 ≤ C t)
    (hQ_int : Integrable Q (volume.restrict (Icc a b)))
    (hCQ_int : Integrable (fun t => C t * Q t) (volume.restrict (Icc a b))) :
    (event_sediment_load a b hab Q C hQ_meas hC_meas hQ_nonneg hC_nonneg hQ_int hCQ_int).1 =
      ∫ t in Icc a b, C t * Q t :=
  rfl

-- Concentration 2 kg/m³ and discharge 3 m³/s over `[0, 1]` carry 6 kg.
example :
    (event_sediment_load 0 1 (by norm_num) (fun _ => 3) (fun _ => 2)
      aemeasurable_const aemeasurable_const (fun _ _ => by norm_num) (fun _ _ => by norm_num)
      (integrable_const _) (integrable_const _)).1 = 6 := by
  change ∫ _ in Icc (0 : ℝ) 1, (2 : ℝ) * 3 = 6
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
  norm_num
