/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.DiffusionLimitedRateCurrentEq
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Field

/-! # Checks for the steady radial current with an interaction potential -/

namespace DomainsTest.Biology.Biophysics.DiffusionLimitedRateCurrentEq

open Filter MeasureTheory Set Topology
open WantedExt.Biology.Biophysics.DiffusionLimitedRateWanted

private theorem zero_potential_hU : ∀ r, (1 : ℝ) ≤ r →
    HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) r) (Ici 1) r :=
  fun r _ => hasDerivWithinAt_const r (Ici 1) 0

private theorem zero_potential_hU0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds

private theorem zero_potential_integrand (r : ℝ) (hr : 0 < r) :
    Real.exp ((fun _ : ℝ => (0 : ℝ)) r / 1) / r ^ 2 = r ^ ((-2 : ℝ)) := by
  simp only [zero_div, Real.exp_zero, one_div]
  rw [← Real.rpow_two, ← Real.rpow_neg (le_of_lt hr)]

private theorem zero_potential_hint :
    IntegrableOn (fun r => Real.exp ((fun _ : ℝ => (0 : ℝ)) r / 1) / r ^ 2) (Ioi 1) := by
  have heq : (fun t : ℝ => t ^ ((-2 : ℝ))) =ᵐ[volume.restrict (Ioi 1)]
      (fun r => Real.exp ((fun _ : ℝ => (0 : ℝ)) r / 1) / r ^ 2) :=
    (ae_restrict_mem measurableSet_Ioi).mono
      fun x hx => (zero_potential_integrand x (zero_lt_one.trans hx)).symm
  exact Integrable.congr (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) heq

private theorem zero_potential_invBeta : invBeta 1 1 (fun _ : ℝ => (0 : ℝ)) = 1 := by
  have heq : (fun r => Real.exp ((fun _ : ℝ => (0 : ℝ)) r / 1) / r ^ 2) =ᵐ[volume.restrict (Ioi 1)]
      (fun t : ℝ => t ^ ((-2 : ℝ))) :=
    (ae_restrict_mem measurableSet_Ioi).mono
      fun x hx => zero_potential_integrand x (zero_lt_one.trans hx)
  have hval : ∫ t in Ioi (1 : ℝ), t ^ ((-2 : ℝ)) = 1 := by
    have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one
    have h2 : ((-2 : ℝ) + 1) = -1 := by norm_num
    rw [h2, Real.one_rpow] at h
    simpa only [neg_div_neg_eq, div_one] using h
  have hInt : ∫ r in Ioi (1 : ℝ), Real.exp ((fun _ : ℝ => (0 : ℝ)) r / 1) / r ^ 2 = 1 :=
    (integral_congr_ae heq).trans hval
  exact hInt

-- At zero potential and bulk value 2, a steady profile exists and its current obeys the law.
example : ∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile 1 1 1 (fun _ => 0) n J ∧ n 1 = 0 ∧
    Tendsto n atTop (𝓝 2) ∧ J = 4 * Real.pi * 1 * 2 / invBeta 1 1 (fun _ => 0) := by
  obtain ⟨⟨n, J, hprof, hnR, hlim⟩, huniq⟩ :=
    current_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 0)
      zero_potential_hU zero_potential_hU0 zero_potential_hint 2
  exact ⟨n, J, hprof, hnR, hlim, huniq n J hprof hnR hlim⟩

-- At zero potential the law evaluates to Smoluchowski's `J = 4π D R n₀` (here `8π`).
example (n : ℝ → ℝ) (J : ℝ) (hn : IsSteadyProfile 1 1 1 (fun _ => 0) n J)
    (hnR : n 1 = 0) (hlim : Tendsto n atTop (𝓝 2)) : J = 8 * Real.pi := by
  have h := (current_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (fun _ => 0) zero_potential_hU zero_potential_hU0 zero_potential_hint 2).2 n J hn hnR hlim
  rw [zero_potential_invBeta, div_one] at h
  linear_combination h

-- At zero bulk value the current vanishes.
example (n : ℝ → ℝ) (J : ℝ) (hn : IsSteadyProfile 1 1 1 (fun _ => 0) n J)
    (hnR : n 1 = 0) (hlim : Tendsto n atTop (𝓝 0)) : J = 0 := by
  have h := (current_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => 0)
    (fun _ => 0) zero_potential_hU zero_potential_hU0 zero_potential_hint 0).2 n J hn hnR hlim
  rw [zero_potential_invBeta, div_one] at h
  simpa only [mul_zero] using h

private theorem coulomb_hU : ∀ r, (1 : ℝ) ≤ r →
    HasDerivWithinAt (fun r : ℝ => 1 / r) ((fun r : ℝ => -1 / r ^ 2) r) (Ici 1) r := by
  intro r hr
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have h := hasDerivWithinAt_inv hr0 (Ici (1 : ℝ))
  have hval : (-(r ^ 2)⁻¹ : ℝ) = -1 / r ^ 2 := by
    have hr2 : (r : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    rw [eq_div_iff hr2, neg_mul, inv_mul_cancel₀ hr2]
  rw [hval] at h
  simpa only [one_div] using h

private theorem coulomb_hU0 : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

private theorem coulomb_hint :
    IntegrableOn (fun r => Real.exp ((1 / r) / 1) / r ^ 2) (Ioi 1) := by
  have hbase : IntegrableOn (fun t : ℝ => t ^ ((-2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hdom : IntegrableOn (fun t : ℝ => Real.exp 1 * t ^ ((-2 : ℝ))) (Ioi 1) :=
    Integrable.const_mul hbase (Real.exp 1)
  have hmeas : AEStronglyMeasurable (fun r : ℝ => Real.exp ((1 / r) / 1) / r ^ 2)
      (volume.restrict (Ioi 1)) := by
    have h1 : ContinuousOn (fun r : ℝ => (1 : ℝ) / r) (Ioi 1) :=
      continuousOn_const.div continuousOn_id fun x hx => (zero_lt_one.trans hx).ne'
    have h2 : ContinuousOn (fun r : ℝ => Real.exp ((1 / r) / 1) / r ^ 2) (Ioi 1) :=
      (Real.continuous_exp.comp_continuousOn (h1.div_const 1)).div
        (continuous_pow 2).continuousOn fun x hx => pow_ne_zero 2 (zero_lt_one.trans hx).ne'
    exact h2.aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono_nonneg hdom hmeas ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx1
    have h1x : (1 : ℝ) / x ≤ 1 := (div_le_one hx0).mpr hx1
    have hexp : Real.exp (1 / x) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1x
    have hrw : (1 : ℝ) / x ^ 2 = x ^ ((-2 : ℝ)) := by
      simp only [one_div]
      rw [← Real.rpow_two, ← Real.rpow_neg (le_of_lt hx0)]
    rw [← hrw, div_one, div_eq_mul_one_div (Real.exp (1 / x)) (x ^ 2)]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)

private theorem coulomb_invBeta : invBeta 1 1 (fun r : ℝ => 1 / r) = Real.exp 1 - 1 := by
  have h1 : ContinuousOn (fun r : ℝ => (1 : ℝ) / r) (Ici 1) :=
    continuousOn_const.div continuousOn_id fun x hx => (zero_lt_one.trans_le hx).ne'
  have hcont : ContinuousWithinAt (fun r : ℝ => -Real.exp (1 / r)) (Ici 1) 1 :=
    (Real.continuous_exp.comp_continuousOn h1).neg 1 (le_refl (1 : ℝ))
  have hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun r : ℝ => -Real.exp (1 / r))
      (Real.exp ((1 / x) / 1) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
    have hx2 : (x : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hx0
    have h1x : HasDerivAt (fun r : ℝ => 1 / r) (-1 / x ^ 2) x := by
      have h := hasDerivAt_inv hx0
      have hval : (-(x ^ 2)⁻¹ : ℝ) = -1 / x ^ 2 := by
        rw [eq_div_iff hx2, neg_mul, inv_mul_cancel₀ hx2]
      rw [hval] at h
      simpa only [one_div] using h
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (1 / r))
        (Real.exp (1 / x) * (-1 / x ^ 2)) x :=
      h1x.exp
    have hneg : HasDerivAt (fun r : ℝ => -Real.exp (1 / r))
        (-(Real.exp (1 / x) * (-1 / x ^ 2))) x :=
      hexp.neg
    have hval : (-(Real.exp (1 / x) * (-1 / x ^ 2)) : ℝ) =
        Real.exp ((1 / x) / 1) / x ^ 2 := by
      rw [div_one, eq_div_iff hx2, neg_mul, mul_assoc, div_eq_mul_inv (-1) (x ^ 2),
        mul_assoc, inv_mul_cancel₀ hx2, mul_one, mul_neg_one, neg_neg]
    rw [hval] at hneg
    exact hneg
  have hexp0 : Tendsto (fun r : ℝ => Real.exp (1 / r)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => Real.exp (1 / r)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp coulomb_hU0
    simpa only [Real.exp_zero] using h
  have hlim : Tendsto (fun r : ℝ => -Real.exp (1 / r)) atTop (𝓝 (-1)) := hexp0.neg
  have h : (∫ x in Ioi (1 : ℝ), Real.exp ((1 / x) / 1) / x ^ 2) =
      -1 - -Real.exp ((1 : ℝ) / 1) :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv coulomb_hint hlim
  rw [div_one (1 : ℝ)] at h
  have h2 : (-1 - -Real.exp 1 : ℝ) = Real.exp 1 - 1 := by ring
  rw [h2] at h
  exact h

-- At nonzero Coulomb potential and bulk value 2, a steady profile exists and its current obeys
-- the law with `invBeta = e - 1`.
example : ∃ (n : ℝ → ℝ) (J : ℝ), IsSteadyProfile 1 1 1 (fun r => -1 / r ^ 2) n J ∧ n 1 = 0 ∧
    Tendsto n atTop (𝓝 2) ∧ J = 4 * Real.pi * 1 * 2 / (Real.exp 1 - 1) := by
  obtain ⟨⟨n, J, hprof, hnR, hlim⟩, huniq⟩ :=
    current_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun r => 1 / r)
      (fun r => -1 / r ^ 2) coulomb_hU coulomb_hU0 coulomb_hint 2
  have hJ := huniq n J hprof hnR hlim
  rw [coulomb_invBeta] at hJ
  exact ⟨n, J, hprof, hnR, hlim, hJ⟩

-- At nonzero Coulomb potential the law evaluates with `invBeta = e - 1`.
example (n : ℝ → ℝ) (J : ℝ) (hn : IsSteadyProfile 1 1 1 (fun r => -1 / r ^ 2) n J)
    (hnR : n 1 = 0) (hlim : Tendsto n atTop (𝓝 2)) :
    J = 4 * Real.pi * 1 * 2 / (Real.exp 1 - 1) := by
  have h := (current_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (fun r => 1 / r)
    (fun r => -1 / r ^ 2) coulomb_hU coulomb_hU0 coulomb_hint 2).2 n J hn hnR hlim
  rw [coulomb_invBeta] at h
  exact h

end DomainsTest.Biology.Biophysics.DiffusionLimitedRateCurrentEq
