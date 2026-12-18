/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraGeneralSpectrumRealization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Checks for the general spectrum realization -/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraGeneralSpectrumRealization

open Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS
open Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
open MeasureTheory

set_option linter.privateModule false

noncomputable section

/-- Every admissible measurable history has the occupation spectrum of an actual
`(2n−1)`-epoch piecewise-constant history. -/
theorem exists_history_same_spectrum {n : ℕ} (hn : 2 ≤ n) (η : ℝ → ℝ) (hmeas : Measurable η)
    (hη : Admissible η) :
    ∃ h : PiecewiseHistory (2 * n - 1), occupationSpectrum n η = occupationSpectrum n h.sizeFn := by
  obtain ⟨_, ⟨h, rfl⟩, he⟩ := general_spectrum_realization hn η hmeas hη
  exact ⟨h, by rw [occupationSpectrum_eq (by omega) h, he]⟩

/-- Hence every class of the occupation spectrum of an admissible history is positive. -/
theorem occupationSpectrum_pos {n : ℕ} (hn : 2 ≤ n) (η : ℝ → ℝ) (hmeas : Measurable η)
    (hη : Admissible η) (i : Fin (n - 1)) : 0 < occupationSpectrum n η i :=
  spectrum_pos hn (by omega) (general_spectrum_realization hn η hmeas hη) i

/-- The constant unit-size history is admissible. -/
theorem admissible_one : Admissible (fun _ : ℝ => (1 : ℝ)) where
  pos _ _ := one_pos
  localRate _ _ := intervalIntegrable_const
  pairSurvival := by
    have hR (t : ℝ) : cumRate (fun _ : ℝ => (1 : ℝ)) t = t := by simp [cumRate]
    simp only [hR]
    exact integrableOn_exp_neg_Ioi 0

/-- Size `1/(1+t)` backward in time (linear growth toward the present) is admissible: its
clock is `t + t²/2`. This history is not piecewise constant. -/
theorem admissible_linear : Admissible (fun t : ℝ => (1 + t)⁻¹) where
  pos t ht := inv_pos.mpr (by linarith)
  localRate t _ := by
    simp only [inv_inv]
    exact (continuous_const.add continuous_id).intervalIntegrable _ _
  pairSurvival := by
    have hR (t : ℝ) : cumRate (fun t : ℝ => (1 + t)⁻¹) t = t + t ^ 2 / 2 := by
      simp only [cumRate, inv_inv]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _)]
      simp [integral_id]
    simp only [hR]
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-(t + t ^ 2 / 2))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) < t := ht
    nlinarith

-- Constant size, three lineages: the spectrum is attained with five epochs.
example : occupationSpectrum 3 (fun _ => 1) ∈ spectrumSet 3 5 :=
  general_spectrum_realization (by decide) _ measurable_const admissible_one

-- Linear growth, four lineages: the spectrum is attained with seven epochs.
example : occupationSpectrum 4 (fun t => (1 + t)⁻¹) ∈ spectrumSet 4 7 :=
  general_spectrum_realization (by decide) _ (measurable_const.add measurable_id).inv
    admissible_linear

-- The same spectrum comes from an explicit seven-epoch piecewise-constant history.
example : ∃ h : PiecewiseHistory 7,
    occupationSpectrum 4 (fun t => (1 + t)⁻¹) = occupationSpectrum 4 h.sizeFn :=
  exists_history_same_spectrum (n := 4) (by decide) _ (measurable_const.add measurable_id).inv
    admissible_linear

-- Its three classes are positive, and its normalized spectrum is a probability vector.
example (i : Fin 3) : 0 < occupationSpectrum 4 (fun t => (1 + t)⁻¹) i :=
  occupationSpectrum_pos (n := 4) (by decide) _ (measurable_const.add measurable_id).inv
    admissible_linear i

example : (∀ i, 0 < normalize (occupationSpectrum 4 (fun t => (1 + t)⁻¹)) i) ∧
    ∑ i, normalize (occupationSpectrum 4 (fun t => (1 + t)⁻¹)) i = 1 :=
  normalized_spectrum_pos_sum (k := 7) (by decide) (by decide)
    ⟨_, general_spectrum_realization (n := 4) (by decide) _
      (measurable_const.add measurable_id).inv admissible_linear, rfl⟩

-- For two lineages the realization uses three epochs.
example : occupationSpectrum 2 (fun t => (1 + t)⁻¹) ∈ spectrumSet 2 3 :=
  general_spectrum_realization (by decide) _ (measurable_const.add measurable_id).inv
    admissible_linear

end

end DomainsTest.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraGeneralSpectrumRealization
