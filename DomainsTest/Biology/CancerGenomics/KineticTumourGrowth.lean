/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the kinetic tumour growth model: the transition functions and the von Bertalanffy
form of the growth law, the degenerate shape and scale at `δ = 0`, the explicit von
Bertalanffy equilibrium at `δ = -1` and Gompertz equilibrium at `δ = 0` (values, zero flux,
stationarity, normalization, moments, tails and uniqueness), the Gompertz limit, averages over
two-point laws of the clinical parameters, and non-vacuity witnesses for the quasi-invariant
limit (a two-point noise law) and for Galerkin stability (a time-independent solution). -/

@[expose] public section

open Domains.Biology.CancerGenomics.KineticTumourGrowth
open Real MeasureTheory Filter Topology Set

namespace DomainsTest.Biology.CancerGenomics.KineticTumourGrowth

/-! ### Transition functions -/

example : transition 1 (-1) 2 = -1 / 4 := by norm_num [transition, rpow_neg_one]

example : transition 2 0 (exp 1) = -1 := by norm_num [transition]

example : Tendsto (fun δ => transition 2 δ (exp 1)) (𝓝 0) (𝓝 (-1)) := by
  simpa using tendsto_transition_zero 2 (exp_pos 1)

-- The von Bertalanffy form `p x ^ (δ + 1) - q x` at `μ = 1`, `δ = -1`, `x_L = 1`, `x = 2`:
-- `p = q = 1 / 2`, so the growth rate is `1 / 2 - 1 = -1 / 2 = 2 Φ_{-1}(2)`.
example : -(1 / (2 * (-1) * (1 : ℝ) ^ (-1 : ℝ))) * (2 : ℝ) ^ ((-1 : ℝ) + 1) -
    -(1 / (2 * (-1))) * 2 = -1 / 2 := by
  rw [← transition_mul_eq (μ := 1) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [transition, rpow_neg_one]

example : Tendsto (fun ε => microTransition 1 (1 / 2) (-1) ε 2 / ε) (𝓝[>] 0) (𝓝 (-1 / 4)) := by
  have h := tendsto_microTransition_div 1 (1 / 2) (by norm_num : (-1 : ℝ) ≠ 0) 2
  rwa [show transition 1 (-1) 2 = -1 / 4 by norm_num [transition, rpow_neg_one]] at h

theorem gamma_two : Gamma 2 = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial]
  norm_num

/-! ### von Bertalanffy growth at `δ = -1`: `μ = σ = x_L = 1`, so `γ = 1`, `k = 2`, `θ = 1` -/

example : amorosoShape 1 1 (-1) = 2 := by norm_num [amorosoShape]

-- The shape and scale formulas are meant for `δ ≠ 0`; at `δ = 0` Lean's conventions give
-- `k = 1` and `θ = x_L`.
example (μ σ : ℝ) : amorosoShape μ σ 0 = 1 := by simp [amorosoShape]

example (μ σ xL : ℝ) : amorosoScale μ σ xL 0 = xL := by simp [amorosoScale]

example : amorosoScale 1 1 1 (-1) = 1 := by norm_num [amorosoScale]

theorem amoroso_explicit {x : ℝ} (hx : 0 < x) :
    amorosoEquilibrium 1 1 1 (-1) x = exp (-(1 / x)) / x ^ 3 := by
  have hk : amorosoShape 1 1 (-1) = 2 := by norm_num [amorosoShape]
  have hθ : amorosoScale 1 1 1 (-1) = 1 := by norm_num [amorosoScale]
  simp only [amorosoEquilibrium, hx, ↓reduceIte, hk, hθ]
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  norm_num [gamma_two]
  exact inv_mul_eq_div _ _

example : amorosoEquilibrium 1 1 1 (-1) 2 = exp (-(1 / 2)) / 8 := by
  rw [amoroso_explicit (by norm_num)]
  norm_num

example : amorosoEquilibrium 1 1 1 (-1) (-1) = 0 := by
  simp [amorosoEquilibrium]

example : flux 1 1 1 (-1) (amorosoEquilibrium 1 1 1 (-1)) 2 = 0 :=
  flux_amorosoEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    -deriv (fun y => transition 1 (-1) (y / 1) * y * amorosoEquilibrium 1 1 1 (-1) y) 2 +
      1 ^ 2 / 2 * deriv (fun y => deriv (fun z => z ^ 2 * amorosoEquilibrium 1 1 1 (-1) z) y) 2 =
        0 :=
  stationary_amorosoEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : ∫ x in Ioi 0, exp (-(1 / x)) / x ^ 3 = 1 :=
  calc ∫ x in Ioi 0, exp (-(1 / x)) / x ^ 3 = ∫ x in Ioi 0, amorosoEquilibrium 1 1 1 (-1) x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => (amoroso_explicit hx).symm
    _ = 1 := integral_amorosoEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∫ x in Ioi 0, x * amorosoEquilibrium 1 1 1 (-1) x = 1 := by
  rw [integral_mul_amorosoEquilibrium_eq_mean (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [amorosoShape, amorosoScale, gamma_two]

-- The second moment is infinite (`k = 2`), the first is finite.
example : ¬ IntegrableOn (fun x => x ^ (2 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) := by
  rw [integrableOn_rpow_mul_amorosoEquilibrium_iff 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [amorosoShape]

example : IntegrableOn (fun x => x ^ (1 : ℝ) * amorosoEquilibrium 1 1 1 (-1) x) (Ioi 0) := by
  rw [integrableOn_rpow_mul_amorosoEquilibrium_iff 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [amorosoShape]

example : Tendsto (fun x => x ^ 3 * amorosoEquilibrium 1 1 1 (-1) x) atTop (𝓝 1) := by
  have h := tendsto_rpow_mul_amorosoEquilibrium_atTop (μ := 1) (σ := 1) (xL := 1)
    (by norm_num : (-1 : ℝ) < 0)
  have hk : amorosoShape 1 1 (-1) = 2 := by norm_num [amorosoShape]
  have hθ : amorosoScale 1 1 1 (-1) = 1 := by norm_num [amorosoScale]
  rw [hk, hθ] at h
  norm_num [gamma_two] at h
  exact h

example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 (-1) f) : f 2 = exp (-(1 / 2)) / 8 := by
  rw [eqOn_amorosoEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf
    (show (2 : ℝ) ∈ Ioi 0 by norm_num), amoroso_explicit (by norm_num)]
  norm_num

/-! ### Gompertz growth at `δ = 0`: `μ = σ = x_L = 1`, so `γ = 1`, `k = -1` -/

theorem lognormal_explicit {x : ℝ} (hx : 0 < x) :
    lognormalEquilibrium 1 1 1 x = exp (-(log x + 1) ^ 2 / 2) / (√(2 * π) * x) := by
  simp only [lognormalEquilibrium, hx, ↓reduceIte]
  norm_num
  ring_nf

example : lognormalEquilibrium 1 1 1 1 = exp (-(1 / 2)) / √(2 * π) := by
  rw [lognormal_explicit one_pos]
  norm_num

example : IsNoFluxEquilibrium 1 1 1 0 (lognormalEquilibrium 1 1 1) :=
  isNoFluxEquilibrium_lognormalEquilibrium (by norm_num) (by norm_num) (by norm_num)

example : flux 1 1 1 0 (lognormalEquilibrium 1 1 1) 2 = 0 :=
  flux_lognormalEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    -deriv (fun y => transition 1 0 (y / 1) * y * lognormalEquilibrium 1 1 1 y) 2 +
      1 ^ 2 / 2 * deriv (fun y => deriv (fun z => z ^ 2 * lognormalEquilibrium 1 1 1 z) y) 2 =
        0 :=
  stationary_lognormalEquilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∫ x in Ioi 0, exp (-(log x + 1) ^ 2 / 2) / (√(2 * π) * x) = 1 :=
  calc ∫ x in Ioi 0, exp (-(log x + 1) ^ 2 / 2) / (√(2 * π) * x) =
        ∫ x in Ioi 0, lognormalEquilibrium 1 1 1 x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => (lognormal_explicit hx).symm
    _ = 1 := integral_lognormalEquilibrium 1 (by norm_num) (by norm_num)

example : ∫ x in Ioi 0, x * lognormalEquilibrium 1 1 1 x = exp (-(1 / 2)) := by
  rw [integral_mul_lognormalEquilibrium_eq_mean (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ∫ x in Ioi 0, x ^ (2 : ℝ) * lognormalEquilibrium 1 1 1 x = 1 := by
  rw [integral_rpow_mul_lognormalEquilibrium 1 2 (by norm_num) (by norm_num)]
  norm_num

example : ∫ x in Ioi 0, (x - exp (-(1 / 2))) ^ 2 * lognormalEquilibrium 1 1 1 x =
    1 - exp (-1) := by
  have h := variance_lognormalEquilibrium (μ := 1) (σ := 1) (xL := 1) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  rw [h, mul_sub, ← exp_add]
  norm_num

example (f : ℝ → ℝ) (hf : IsNoFluxEquilibrium 1 1 1 0 f) :
    f 1 = exp (-(1 / 2)) / √(2 * π) := by
  rw [eqOn_lognormalEquilibrium (by norm_num) (by norm_num) (by norm_num) hf
    (show (1 : ℝ) ∈ Ioi 0 by norm_num), lognormal_explicit one_pos]
  norm_num

/-! ### The Gompertz limit of the von Bertalanffy equilibria -/

example : Tendsto (fun δ => amorosoEquilibrium 1 1 1 δ 1) (𝓝[<] 0)
    (𝓝 (exp (-(1 / 2)) / √(2 * π))) := by
  have h := tendsto_amorosoEquilibrium_lognormalEquilibrium (μ := 1) (σ := 1) (xL := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos
  rwa [lognormal_explicit one_pos, show exp (-(log 1 + 1) ^ 2 / 2) / (√(2 * π) * 1) =
    exp (-(1 / 2)) / √(2 * π) by norm_num] at h

/-! ### Averaging over the clinical parameters: a fair coin on `Bool` -/

private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_coin (g : Bool → ℝ) : ∫ b, g b ∂coin = (g true + g false) / 2 := by
  have h1 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [coin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Growth rate `μ = 1` or `μ = 2` with probability `1 / 2` each: the mixture of the two
-- lognormal equilibria is a probability density.
example : ∫ x in Ioi 0, (lognormalEquilibrium 1 1 1 x + lognormalEquilibrium 2 1 1 x) / 2 = 1 := by
  have h := integral_integral_lognormalEquilibrium coin (μ := fun b => if b then 1 else 2)
    (σ := fun _ => 1) (xL := fun _ => 1) (measurable_of_countable _) measurable_const
    measurable_const (fun b => by cases b <;> norm_num) (fun _ => one_ne_zero)
  simp only [integral_coin, ↓reduceIte, Bool.false_eq_true] at h
  exact h

-- Growth exponent `δ = -1` or `δ = -1 / 2` with probability `1 / 2` each.
example : ∫ x in Ioi 0,
    (amorosoEquilibrium 1 1 1 (-1) x + amorosoEquilibrium 1 1 1 (-1 / 2) x) / 2 = 1 := by
  have h := integral_integral_amorosoEquilibrium coin (μ := fun _ => 1) (σ := fun _ => 1)
    (xL := fun _ => 1) (δ := fun b => if b then -1 else -1 / 2) measurable_const
    measurable_const measurable_const (measurable_of_countable _) (fun _ => one_pos)
    (fun _ => one_ne_zero) (fun _ => one_pos) (fun b => by cases b <;> norm_num)
  simp only [integral_coin, ↓reduceIte, Bool.false_eq_true] at h
  exact h

/-! ### Quasi-invariant limit: a two-point noise law `η = ±√ε` with `σ = 1` -/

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

-- `φ(x) = x²`, `Φε(ε, y) = ε Φ_{-1}(y)`, `x = 2`: the limit is
-- `Φ_{-1}(2) · 2 · 4 + (1 / 2) · 4 · 2 = -2 + 4 = 2`.
example : Tendsto (fun ε => collisionIncrement (fun y => ε * transition 1 (-1) y)
    (twoPoint ε) 1 (fun x => x ^ 2) 2 / ε) (𝓝[>] 0) (𝓝 2) := by
  have hd : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x; simp
  have hdd : deriv (deriv fun x : ℝ => x ^ 2) = fun _ => 2 := by
    rw [hd]; funext x; simp
  have h := tendsto_collisionIncrement_div (μ := 1) (σ := 1) (xL := 1) (δ := -1) (x := 2)
    (Φε := fun ε y => ε * transition 1 (-1) y) (ν := twoPoint) (φ := fun x => x ^ 2) (K := 0)
    (by fun_prop) (by rw [hd]; fun_prop) (by rw [hdd]; exact LipschitzWith.const 2)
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
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : ε ≠ 0 := ne_of_gt hε
      field_simp)
  have hgen : fokkerPlanckGenerator 1 1 1 (-1) (fun x => x ^ 2) 2 = 2 := by
    rw [fokkerPlanckGenerator, hdd, hd]
    norm_num [transition, rpow_neg_one]
  rwa [hgen] at h

/-! ### Galerkin stability: the time-independent solution `f̂₀(τ, x) = e^{-x}` with
`A = D = 0` -/

example : galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) 1 ≤
    galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) 0 := by
  have hconst : galerkinEnergy (M := 0) (fun _ _ x => exp (-x)) =
      fun _ => ∑ _k : Fin 1, ∫ x in Ioi 0, exp (-x) ^ 2 := by
    funext τ; rfl
  have h := galerkinEnergy_le (M := 0) (CA := 0) (A := fun _ _ _ => 0) (A' := fun _ _ _ => 0)
    (f := fun _ _ x => exp (-x))
    (D := fun _ => 0) (fx := fun _ _ x => -exp (-x)) (G' := fun _ _ _ => 0)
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
    (fun _ _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (τ := 1) (by norm_num)
  simpa using h

end DomainsTest.Biology.CancerGenomics.KineticTumourGrowth
