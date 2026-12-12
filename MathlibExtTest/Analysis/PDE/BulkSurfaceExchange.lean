/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.BulkSurfaceExchange
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Analysis.Calculus.Deriv.Basic

open BulkSurfaceTransport MeasureTheory Set

-- Nonzero exchange: the two masses change at opposite unit rates, including the endpoints.
private theorem transfer : IsWeakExchangeBalance (Measure.dirac (0 : ℝ)) (Measure.dirac 0)
    (Icc (0 : ℝ) 1) (fun t _ => 1 - t) (fun t _ => t) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) := by
  intro φ hφ t ht
  refine ⟨integrable_dirac (by simp), integrable_dirac (by simp), integrable_dirac (by simp),
    integrable_dirac (by simp), integrable_dirac (by simp), ?_, ?_⟩
  · simpa using (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const
      (φ 0)).hasDerivWithinAt
  · simpa using ((hasDerivAt_id t).mul_const (φ 0)).hasDerivWithinAt

example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ _ : ℝ, 1 - t ∂Measure.dirac 0) + (∫ _ : ℝ, t ∂Measure.dirac 0) = 1 := by
  have h := transfer.mass_eq convex_Icc (s := 0) (by simp) ht
  simpa using h
