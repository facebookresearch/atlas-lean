/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Function.LpPointwiseLimits

/-! # Checks of pointwise limits and boundary cases of $L^p$ convergence -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

-- At a fractional exponent, the limit in norm agrees almost everywhere with a pointwise limit.
example {g : Bool → ℝ} (hg : ∀ᵐ x ∂(Measure.dirac true),
    Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (g x))) : g =ᵐ[Measure.dirac true] 0 := by
  apply ae_eq_of_tendsto_lpNorm_sub_of_tendsto_ae (p := (2 : ℝ≥0∞)⁻¹)
    (F := fun _ : ℕ ↦ (0 : Bool → ℝ)) (by norm_num) (fun _ ↦ MemLp.zero) MemLp.zero _ hg
  simp

-- The L∞ endpoint controls a whole sequence on one common conull set.
example : ∃ N : Set Bool, MeasurableSet N ∧ Measure.dirac true N = 0 ∧
    TendstoUniformlyOn (fun _ : ℕ ↦ (0 : Bool → ℝ)) 0 atTop Nᶜ := by
  apply exists_null_tendstoUniformlyOn_of_tendsto_lpNorm_top
  · intro n; simp
  · simp

-- Both endpoints belong to the everywhere-unbounded example; neither may be discarded.
example : ∃ F : ℕ → ℝ → ℝ, Tendsto (fun n ↦ lpNorm (F n) 1
    (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) ∧
    ¬ BddAbove (range fun n ↦ F n 0) ∧ ¬ BddAbove (range fun n ↦ F n 1) := by
  obtain ⟨F, _, hnorm, hu⟩ := exists_integrable_tendsto_lpNorm_zero_unbounded_everywhere
  exact ⟨F, hnorm, hu 0 (by simp), hu 1 (by simp)⟩
