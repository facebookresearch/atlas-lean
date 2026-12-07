/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the bundled statement at `μ = σ = x_L = 1`: the quasi-invariant limit for logistic
growth (`δ = 1`) with a two-point noise law and a test density on `[1, 2]`, Gompertz uniqueness
and thin tails, von Bertalanffy uniqueness, fat tails and polynomial decay at `δ = -1` (shape
`k = 2`, scale `θ = 1`), the Gompertz limit, and Galerkin stability for a time-independent
solution. -/

@[expose] public section

open Domains.Biology.CancerGenomics.KineticTumourGrowth
open Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
open Real MeasureTheory Filter Topology Set

namespace DomainsTest.Biology.CancerGenomics.KineticTumourFokkerPlanck

theorem amorosoShape_one_one_neg_one : amorosoShape 1 1 (-1) = 2 := by
  norm_num [amorosoShape]

theorem amorosoScale_one_one_one_neg_one : amorosoScale 1 1 1 (-1) = 1 := by
  norm_num [amorosoScale]

theorem gamma_two : Gamma 2 = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
  norm_num

/-! ### Quasi-invariant limit -/

private noncomputable def twoPoint (ε : ℝ) : Measure ℝ :=
  (2⁻¹ : ENNReal) • Measure.dirac (√ε) + (2⁻¹ : ENNReal) • Measure.dirac (-√ε)

private instance (ε : ℝ) : IsProbabilityMeasure (twoPoint ε) :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_twoPoint (ε : ℝ) (g : ℝ → ℝ) :
    ∫ η, g η ∂twoPoint ε = (g √ε + g (-√ε)) / 2 := by
  have h1 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac (√ε)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac (-√ε)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [twoPoint, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma integrable_twoPoint (ε : ℝ) (g : ℝ → ℝ) : Integrable g (twoPoint ε) :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

-- Logistic growth `δ = 1`, transitions `Φε(ε, y) = ε Φ_1(y)`, noise `η = ±√ε` (so `σ = 1`),
-- test function `φ(x) = x` and test density the indicator of `[1, 2]`: the rescaled weak collision
-- term tends to `∫_{[1, 2]} Φ_1(x) x dx`, with `Φ_1(x) = (1 - x) / 2`.
example : Tendsto (fun ε => ∫ x in Ioi 0, collisionIncrement (fun y => ε * transition 1 1 y)
      (twoPoint ε) 1 (fun x => x) x / ε * (Icc 1 2).indicator (fun _ => 1) x) (𝓝[>] 0)
    (𝓝 (∫ x in Ioi 0, (1 - x) * x / 2 * (Icc 1 2).indicator (fun _ => 1) x)) := by
  have hd : deriv (fun x : ℝ => x) = fun _ => 1 := by
    funext x; simp
  have hdd : deriv (deriv fun x : ℝ => x) = fun _ => 0 := by
    rw [hd]; funext x; simp
  have ht : ∀ y, transition 1 1 y = (1 - y) / 2 := fun y => by
    simp only [transition, one_ne_zero, ↓reduceIte, rpow_one]
    ring
  have hP : Continuous fun x : ℝ => x * ((1 + x) / 2) + x ^ 2 * ((1 + x) / 2) ^ 2 +
      x ^ 3 * ((1 + x) / 2) ^ 3 + x ^ 2 + x ^ 3 := by fun_prop
  obtain ⟨hq, -⟩ := fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero
    one_pos
  have h := hq 1 1 0 (fun ε y => ε * transition 1 1 y) twoPoint (fun x => x)
    ((Icc 1 2).indicator fun _ => 1) (fun x => (1 + x) / 2) 0 (by fun_prop)
    (by rw [hd]; fun_prop) (by rw [hdd]; exact LipschitzWith.const 0)
    (fun x => by rw [hd]; simp) (fun x => by rw [hdd]; simp)
    (fun ε _ => integrable_twoPoint ε _)
    (fun ε _ => by rw [integral_twoPoint]; ring)
    (fun ε hε => by rw [integral_twoPoint, neg_sq, sq_sqrt hε.le]; ring)
    (by
      have hs : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
        have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      rw [integral_twoPoint, abs_neg, abs_of_nonneg (sqrt_nonneg ε)]
      have hsq : √ε ^ 2 = ε := sq_sqrt hε.le
      rw [show √ε ^ 3 = ε * √ε by rw [pow_succ, hsq]]
      field_simp
      ring)
    (fun x _ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : ε ≠ 0 := ne_of_gt hε
      field_simp)
    (fun ε _ => by simp only [ht]; fun_prop)
    (fun ε hε x hx => by
      have hx : 0 < x := hx
      rw [ht, abs_mul, abs_of_pos hε, div_one]
      gcongr
      rw [abs_le]
      constructor <;> linarith)
    (measurable_const.indicator measurableSet_Icc)
    (fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x)
    (by
      have heq : (fun x : ℝ => (x * ((1 + x) / 2) + x ^ 2 * ((1 + x) / 2) ^ 2 +
          x ^ 3 * ((1 + x) / 2) ^ 3 + x ^ 2 + x ^ 3) * (Icc 1 2).indicator (fun _ => 1) x) =
          (Icc 1 2).indicator fun x => x * ((1 + x) / 2) + x ^ 2 * ((1 + x) / 2) ^ 2 +
            x ^ 3 * ((1 + x) / 2) ^ 3 + x ^ 2 + x ^ 3 := by
        funext x
        by_cases hx : x ∈ Icc (1 : ℝ) 2 <;> simp [hx]
      rw [heq]
      exact ((integrable_indicator_iff measurableSet_Icc).mpr hP.integrableOn_Icc).integrableOn)
  have hR : ∫ x in Ioi 0, fokkerPlanckGenerator 1 1 1 1 (fun x => x) x *
      (Icc 1 2).indicator (fun _ => 1) x =
      ∫ x in Ioi 0, (1 - x) * x / 2 * (Icc 1 2).indicator (fun _ => 1) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      simp only [fokkerPlanckGenerator]
      rw [hdd, hd]
      simp only [ht, div_one]
      ring
  rwa [hR] at h

/-! ### Equilibria -/

-- Gompertz growth: the equilibrium is the lognormal law, which has a finite fifth moment.
example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 0 f) :
    f 3 = lognormalEquilibrium 1 1 1 3 ∧
      IntegrableOn (fun x => x ^ (5 : ℝ) * lognormalEquilibrium 1 1 1 x) (Ioi 0) := by
  obtain ⟨-, ⟨-, huniq, hmom⟩, -⟩ :=
    fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos
  exact ⟨huniq f hf (show (3 : ℝ) ∈ Ioi 0 by norm_num), hmom 5⟩

-- von Bertalanffy growth at `δ = -1`: the equilibrium is the Amoroso law with shape `2`, whose
-- first moment is finite, whose second moment is infinite, and which decays like `x ^ -3`.
example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 (-1) f) :
    f 3 = amorosoEquilibrium 1 1 1 (-1) 3 ∧
      IntegrableOn (fun x => x ^ (1 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) ∧
      ¬ IntegrableOn (fun x => x ^ (2 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) ∧
      Tendsto (fun x => x ^ 3 * amorosoEquilibrium 1 1 1 (-1) x) atTop (𝓝 1) := by
  obtain ⟨-, -, hvb, -⟩ :=
    fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos
  obtain ⟨-, huniq, htail, hdecay⟩ := hvb (-1) (by norm_num)
  rw [amorosoShape_one_one_neg_one] at htail hdecay
  rw [amorosoScale_one_one_one_neg_one] at hdecay
  refine ⟨huniq f hf (show (3 : ℝ) ∈ Ioi 0 by norm_num), (htail 1).mpr (by norm_num),
    fun h => lt_irrefl _ ((htail 2).mp h), ?_⟩
  norm_num [gamma_two] at hdecay
  exact hdecay

-- The closed-form equilibria are equilibria.
example : IsNoFluxEquilibrium 1 1 1 (-1) (amorosoEquilibrium 1 1 1 (-1)) :=
  ((fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos).2.2.1
    (-1) (by norm_num)).1

-- The Gompertz limit at `x = 2`.
example : Tendsto (fun δ => amorosoEquilibrium 1 1 1 δ 2) (𝓝[<] 0)
    (𝓝 (lognormalEquilibrium 1 1 1 2)) :=
  (fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero one_pos).2.2.2.1 2
    (by norm_num)

/-! ### Stochastic Galerkin stability: `f̂₀(τ, x) = e^{-x}` with `A = D = 0` -/

example (τ : ℝ) (hτ : 0 ≤ τ) : galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) τ ≤
    galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) 0 := by
  have hconst : galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) =
      fun _ => ∑ _k : Fin 1, ∫ x in Ioi 0, exp (-x) ^ 2 := by
    funext τ; rfl
  have h := (fokkerPlanck_equilibria (μ := 1) (σ := 1) (xL := 1) one_pos one_ne_zero
    one_pos).2.2.2.2 0 0 (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 0)
    (fun _ _ x => exp (-x)) (fun _ _ x => -exp (-x)) (fun _ _ _ => 0)
    (fun _ _ _ => rfl) (fun _ _ x _ => hasDerivAt_const x 0) (fun _ _ _ _ => by simp)
    (fun _ _ => le_rfl)
    (fun _ _ x _ _ => by simpa using (hasDerivAt_neg x).exp)
    (fun _ _ x _ _ => by simpa using hasDerivAt_const x (0 : ℝ))
    (fun _ τ _ _ _ => hasDerivAt_const τ _)
    (fun τ _ => by rw [hconst]; simpa using hasDerivAt_const τ _)
    (by rw [hconst]; exact continuousWithinAt_const)
    (fun _ _ _ => by
      refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)).congr_fun
        (fun x _ => ?_) measurableSet_Ioi
      rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * -x = -2 * x by push_cast; ring])
    (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) τ hτ
  simpa using h

end DomainsTest.Biology.CancerGenomics.KineticTumourFokkerPlanck
