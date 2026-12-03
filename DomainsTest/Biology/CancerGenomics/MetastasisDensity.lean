/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MetastasisDensity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Tests for the metastasis density with angiogenesis

On the square with `a = 1`, `c = 4`, `d = 1` (`b = 8`), a constant emission rate `β = 1` and a
tent birth distribution `N(x, θ) = max 0 (2 - x) / 8` concentrated near the side `x = 1` satisfy
the standing hypotheses (9). For them the Malthusian transform is `1 / λ`, so the Malthus parameter
is `λ₀ = 1`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.MetastasisDensity

open Domains.Biology.CancerGenomics.HahnfeldtAngiogenesis
open Domains.Biology.CancerGenomics.MetastasisDensity

/-- Rates `a = 1`, `c = 4`, `d = 1`. -/
noncomputable def p₀ : Params := ⟨1, 4, 1, one_pos, one_pos, by norm_num⟩

theorem p₀_b : p₀.b = 8 := by
  change ((4 : ℝ) / 1) ^ ((3 : ℝ) / 2) = 8
  rw [div_one, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Arc length on `Γ` has total mass `4 (b - 1) = 28`. -/
example : boundaryMeasure p₀ univ = 28 := by
  simp only [boundaryMeasure, FunLike.coe_add, Pi.add_apply, p₀_b]
  rw [Measure.map_apply (by fun_prop : Measurable fun θ : ℝ => ((1 : ℝ), θ)) MeasurableSet.univ,
    Measure.map_apply (by fun_prop : Measurable fun x : ℝ => (x, (8 : ℝ))) MeasurableSet.univ,
    Measure.map_apply (by fun_prop : Measurable fun θ : ℝ => ((8 : ℝ), θ)) MeasurableSet.univ,
    Measure.map_apply (by fun_prop : Measurable fun x : ℝ => (x, (1 : ℝ))) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show (8 : ℝ) - 1 = 7 by norm_num, ENNReal.ofReal_ofNat]
  norm_num

/-- The tent birth distribution `N(x, θ) = max 0 (2 - x) / 8`. -/
noncomputable def N₀ (z : ℝ × ℝ) : ℝ := 1 / 8 * max 0 (2 - z.1)

theorem integral_tent :
    ∫ x in Ioo (1 : ℝ) 8, 1 / 8 * max 0 (2 - x) = 1 / 16 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ∫ x in (1 : ℝ)..2, 1 / 8 * max 0 (2 - x) = ∫ x in (1 : ℝ)..2, 1 / 8 * (2 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [max_eq_right (sub_nonneg.2 hx.2)]
  have h2 : ∫ x in (2 : ℝ)..8, 1 / 8 * max 0 (2 - x) = ∫ x in (2 : ℝ)..8, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [max_eq_left (sub_nonpos.2 hx.1), mul_zero]
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  norm_num

theorem measurable_N₀ : Measurable N₀ := (by unfold N₀; fun_prop : Continuous N₀).measurable

/-- A non-vacuity witness for `Data`: `β = 1` and the tent distribution `N₀`. -/
noncomputable def D₀ : Data p₀ where
  β := fun _ => 1
  N := N₀
  measurable_β := measurable_const
  β_nonneg := fun _ => zero_le_one
  bddAbove_β := ⟨1, by rintro _ ⟨z, rfl⟩; exact le_rfl⟩
  measurable_N := measurable_N₀
  lipschitzOnWith_N := by
    refine ⟨1, LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun z w => ?_)⟩
    simp only [N₀, Real.dist_eq, NNReal.coe_one, one_mul]
    calc |1 / 8 * max 0 (2 - z.1) - 1 / 8 * max 0 (2 - w.1)|
        = 1 / 8 * |max (2 - z.1) 0 - max (2 - w.1) 0| := by
          rw [← mul_sub, abs_mul, max_comm 0, max_comm 0]; norm_num
      _ ≤ 1 / 8 * |(2 - z.1) - (2 - w.1)| := 
          mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (by norm_num)
      _ ≤ |z.1 - w.1| := by
          rw [show (2 - z.1) - (2 - w.1) = -(z.1 - w.1) by ring, abs_neg]
          linarith [abs_nonneg (z.1 - w.1)]
      _ ≤ dist z w := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  N_nonneg := fun σ _ => mul_nonneg (by norm_num) (le_max_left _ _)
  corner_not_mem_closure_support_N := by
    have hsub : p₀.boundary ∩ Function.support N₀ ⊆ {z : ℝ × ℝ | z.1 ≤ 2} := by
      rintro z ⟨-, hz⟩
      by_contra h
      simp only [mem_ofPred_eq, not_le] at h
      exact hz (by simp [N₀, max_eq_left (sub_nonpos.2 h.le)])
    intro hmem
    have := closure_minimal hsub (isClosed_le continuous_fst continuous_const) hmem
    simp only [mem_ofPred_eq, p₀_b] at this
    norm_num at this
  integral_N := by
    rw [integral_boundaryMeasure p₀ measurable_N₀ ⟨1, fun σ hσ => ?_⟩]
    · simp only [N₀, p₀_b]
      rw [integral_tent]
      simp only [setIntegral_const, Real.volume_real_Ioo]
      norm_num
    · have hx : 1 ≤ σ.1 := hσ.1.1.1
      rw [N₀, abs_of_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))]
      have : max 0 (2 - σ.1) ≤ 1 := max_le zero_le_one (by linarith)
      linarith

theorem lintegral_N₀ : ∫⁻ σ, ENNReal.ofReal (N₀ σ) ∂boundaryMeasure p₀ = 1 := by
  change ∫⁻ σ, ENNReal.ofReal (D₀.N σ) ∂boundaryMeasure p₀ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal D₀.integrable_N
    (Filter.Eventually.of_forall fun σ => mul_nonneg (by norm_num) (le_max_left _ _)),
    D₀.integral_N, ENNReal.ofReal_one]

theorem malthusTransform_D₀ (r : ℝ) :
    malthusTransform p₀ D₀ r = ∫⁻ τ in Ioi 0, ENNReal.ofReal (Real.exp (-(r * τ))) := by
  refine lintegral_congr fun τ => ?_
  change ∫⁻ σ, ENNReal.ofReal (N₀ σ * 1 * Real.exp (-(r * τ))) ∂boundaryMeasure p₀ = _
  simp_rw [mul_one, ENNReal.ofReal_mul' (Real.exp_pos _).le]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_N₀, one_mul]

/-- Hypothesis (18) holds: the total offspring number is infinite. -/
theorem one_lt_malthusTransform_D₀ : 1 < malthusTransform p₀ D₀ 0 := by
  rw [malthusTransform_D₀]
  simp

/-- The spectral equation holds at `λ = 1`. -/
theorem malthusTransform_D₀_one : malthusTransform p₀ D₀ 1 = 1 := by
  have hint : Integrable (fun τ : ℝ => Real.exp (-τ)) (volume.restrict (Ioi 0)) := by
    have h := exp_neg_integrableOn_Ioi 0 one_pos
    simp only [neg_mul, one_mul] at h
    exact h
  rw [malthusTransform_D₀]
  simp_rw [one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

/-- For the constant emission rate `β = 1` the Malthus parameter is `λ₀ = 1`. -/
example : ∀ r : ℝ, malthusTransform p₀ D₀ r = 1 → r = 1 := by
  obtain ⟨⟨r₀, hr₀, huniq⟩, -⟩ := existsUnique_malthusTransform_eq_one p₀ D₀
    one_lt_malthusTransform_D₀
  intro r hr
  rw [huniq r hr, ← huniq 1 malthusTransform_D₀_one]

/-- The spectral equation fails at `λ = 2`. -/
example : malthusTransform p₀ D₀ 2 ≠ 1 := by
  intro h
  obtain ⟨⟨r₀, -, huniq⟩, -⟩ := existsUnique_malthusTransform_eq_one p₀ D₀
    one_lt_malthusTransform_D₀
  have := (huniq 2 h).trans (huniq 1 malthusTransform_D₀_one).symm
  norm_num at this

/-! ### The weak formulations admit the zero solution -/

theorem integral_zero_mul (g : ℝ × ℝ → ℝ) :
    ∫ z, (0 : Lp ℝ 1 (squareMeasure p₀)) z * g z ∂squareMeasure p₀ = 0 := by
  have h : (fun z => (0 : Lp ℝ 1 (squareMeasure p₀)) z * g z) =ᵐ[squareMeasure p₀]
      fun _ => (0 : ℝ) :=
    (Lp.coeFn_zero ℝ 1 (squareMeasure p₀)).mono fun z hz => by dsimp only; rw [hz]; simp
  rw [integral_congr_ae h, integral_zero]

theorem integral_mul_zero (g : ℝ × ℝ → ℝ) :
    ∫ z, g z * (0 : Lp ℝ 1 (squareMeasure p₀)) z ∂squareMeasure p₀ = 0 := by
  simp_rw [mul_comm (g _)]
  exact integral_zero_mul g

example : IsTestFunction p₀ 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

example : IsGeneratorPair p₀ D₀ 0 0 := by
  intro φ _
  rw [integral_zero_mul, integral_mul_zero, integral_zero_mul]
  ring

example : IsWeakSolution p₀ D₀ 0 (fun _ _ => 0) 0 := by
  intro T _ φ _
  simp only [ContinuousMap.zero_apply, integral_zero_mul, integral_mul_zero, mul_zero, add_zero,
    zero_mul, integral_zero, intervalIntegral.integral_zero, sub_zero]

end DomainsTest.Biology.CancerGenomics.MetastasisDensity
