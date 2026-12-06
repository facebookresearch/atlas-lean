/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for mutant generations under bounded random fitness increments

Concrete positive and negative checks of the exponents, mutation-rate weights, limit constants,
mean integrals, compound Poisson laws, clone-size intensities, scales and power-law mean measures
of `Domains.Biology.CancerGenomics.RandomFitnessGenerations`, and an instance of Theorem 1 for
the uniform increment density on `[0, 1]`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open MathlibExt.Probability.LinearBirthDeath
open Domains.Biology.CancerGenomics.RandomFitnessGenerations

namespace DomainsTest.Biology.CancerGenomics.RandomFitnessGenerations

/-! ### Exponents and weights -/

/-- `k + p_k` for `λ₀ = b = 1`, `k = 2` is `3 + 3/2`. -/
example : typicalExponent 1 1 2 = 9 / 2 := by
  norm_num [typicalExponent, Finset.sum_range_succ]

/-- With positive increments the exponent exceeds `k`. -/
example : typicalExponent 1 1 2 ≠ 2 := by
  norm_num [typicalExponent, Finset.sum_range_succ]

/-- Without increments (`b = 0`) the exponent is exactly `k`. -/
example : typicalExponent 1 0 3 = 3 := by
  norm_num [typicalExponent, Finset.sum_range_succ]

example : (2 : ℝ) < typicalExponent 1 1 2 :=
  nat_lt_typicalExponent (by norm_num) (by norm_num) (by norm_num)

example : typicalExponent 2 1 1 = 1 + 1 / 2 := typicalExponent_one 1 (by norm_num)

example : typicalExponent 1 1 2 = (1 + (1 + 1) * 1) / 1 + typicalExponent (1 + 1) 1 1 := by
  exact_mod_cast typicalExponent_succ 1 1 1

private theorem four_rpow_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `u_{1,2} = 4 · 4^{1/2} = 8` for constant rates `4`, `λ₀ = b = 1`. -/
example : mutationWeight 1 1 (fun _ => 4) 2 = 8 := by
  simp only [mutationWeight, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [four_rpow_half]

/-- The weight is not the plain product `u₁ u₂ = 16` of the rates. -/
example : mutationWeight 1 1 (fun _ => 4) 2 ≠ 16 := by
  simp only [mutationWeight, Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [four_rpow_half]

/-- A zero first mutation rate gives a zero weight. -/
example : mutationWeight 1 1 (fun _ => 0) 1 = 0 := by
  norm_num [mutationWeight]

example : mutationWeight 1 1 (fun _ => 4) 2 =
    (fun _ => (4 : ℝ)) 1 * mutationWeight (1 + 1) 1 (fun j => (fun _ => (4 : ℝ)) (j + 1)) 1 ^
      ((1 : ℝ) / (1 + 1)) :=
  mutationWeight_succ (by norm_num) (by norm_num) (fun _ => by norm_num) 1

/-! ### Limit constants -/

private theorem gamma_three_halves_pos : 0 < Gamma (1 + 1 / (1 + 1)) :=
  Real.Gamma_pos_of_pos (by norm_num)

private theorem gamma_half_pos : 0 < Gamma (1 - 1 / (1 + 1)) :=
  Real.Gamma_pos_of_pos (by norm_num)

private theorem gamma_half_pos' : 0 < Gamma (1 / (1 + 1)) :=
  Real.Gamma_pos_of_pos (by norm_num)

/-- The step constant vanishes without increments, through `Γ(0) = 0`. -/
example : stepConst 2 1 0 = 0 := by
  simp [stepConst, Real.Gamma_zero]

/-- The step constant is positive for `a = 2`, `λ = b = 1`. -/
example : 0 < stepConst 2 1 1 := by
  have h : 0 < ((2 + 1) / (1 + 1) : ℝ) ^ (-1 + 1 / (1 + 1) : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  unfold stepConst
  have := gamma_three_halves_pos
  have := gamma_half_pos
  positivity

example (gb b a l : ℝ) : limitConst gb b 0 a l = 1 := rfl

/-- A vanishing density at `b` makes every positive-generation constant vanish. -/
example : limitConst 0 1 1 2 1 = 0 := by
  simp [limitConst]

example : limitConst 1 1 1 2 1 = firstConst 1 2 1 1 := limitConst_one 1 2 one_pos zero_le_one

example : limitConst 1 1 2 2 1 = ∏ j ∈ Finset.range 2, (1 * ((1 + (2 : ℕ) * 1) / (1 + j * 1)) *
    stepConst (2 + j * 1) (1 + j * 1) 1) ^ ((1 : ℝ) / (1 + j * 1)) :=
  limitConst_eq_prod (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)

/-- `c_1(1, 1) > 0` for `g(b) = 1`, `a₀ = 2`. -/
example : 0 < firstConst 1 2 1 1 := by
  have h : 0 < ((2 + 1) / (1 + 1) : ℝ) ^ (-1 / (1 + 1) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold firstConst
  have := gamma_half_pos
  have := gamma_half_pos'
  positivity

/-- A zero density at `b` gives `c_1 = 0`. -/
example : firstConst 0 2 1 1 = 0 := by
  simp [firstConst]

/-- `A_1(1, 1) > 0` for `g(b) = 1`, `a₀ = 2`. -/
example : 0 < poissonConst 1 2 1 1 := by
  have h : 0 < ((1 + 1) / (2 + 1) : ℝ) ^ (1 / (1 + 1) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  unfold poissonConst
  have := gamma_half_pos'
  positivity

/-- A zero density at `b` gives `A_1 = 0`. -/
example : poissonConst 0 2 1 1 = 0 := by
  simp [poissonConst]

example : poissonConst 1 2 1 1 * Gamma (1 - 1 / (1 + 1)) = firstConst 1 2 1 1 :=
  poissonConst_mul_Gamma 1 (by norm_num) one_pos zero_le_one

/-! ### Mean integrals -/

example (b l r : ℝ) (g : ℝ → ℝ) (u : ℕ → ℝ) : meanFrom b g u 0 l r = exp (l * r) := rfl

/-- A zero first mutation rate gives a zero first-generation mean. -/
example (b l r : ℝ) (g : ℝ → ℝ) : meanFrom b g (fun _ => 0) 1 l r = 0 := by
  simp [meanFrom]

/-- With density `g(x) = x` on `[0, 1]`, `λ = 0` and unit rates, `M₁(1) = e - 2`. -/
theorem meanFrom_id : meanFrom 1 id (fun _ => 1) 1 0 1 = exp 1 - 2 := by
  rw [meanFrom_one]
  have h : ∀ x : ℝ, id x * (exp ((0 + x) * 1) * ((1 - exp (-(x * 1))) / x)) = exp x - 1 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp only [id, zero_add, mul_one]
      field_simp
      rw [mul_sub, mul_one, ← Real.exp_add]
      simp
  simp only [h]
  rw [intervalIntegral.integral_sub (Real.continuous_exp.intervalIntegrable 0 1)
    intervalIntegrable_const, integral_exp]
  norm_num
  ring

/-- That mean is not zero. -/
example : meanFrom 1 id (fun _ => 1) 1 0 1 ≠ 0 := by
  rw [meanFrom_id]
  have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
  linarith

/-! ### Compound Poisson laws and clone-size intensities -/

/-- The compound Poisson law of the zero intensity is the point mass at `0`. -/
theorem compoundPoissonLaw_zero : compoundPoissonLaw 0 = Measure.dirac 0 := by
  ext s hs
  rw [compoundPoissonLaw, Measure.sum_apply _ hs, tsum_eq_single 0]
  · simp [Measure.convPow_zero]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [Measure.convPow_succ]

/-- The compound Poisson law of `δ₁` is the Poisson law of mean `1`. -/
theorem compoundPoissonLaw_dirac_one (n : ℕ) :
    compoundPoissonLaw (Measure.dirac 1) {n} = ENNReal.ofReal (exp (-1) / n.factorial) := by
  rw [compoundPoissonLaw, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp [Measure.convPow_dirac]
  · intro m hm
    simp [Measure.convPow_dirac, hm]

/-- The compound Poisson law of `δ₁` is not the point mass at `0`. -/
example : compoundPoissonLaw (Measure.dirac 1) ≠ Measure.dirac 0 := by
  intro h
  have h0 := compoundPoissonLaw_dirac_one 0
  rw [h] at h0
  simp only [Measure.dirac_apply_of_mem (mem_singleton 0), Nat.factorial_zero, Nat.cast_one,
    div_one] at h0
  have : exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h1 := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (exp_pos _).le] at h1
  linarith

/-- Without mutations (`u₁ = 0`) the clone-size intensity is zero. -/
theorem firstClusterIntensity_zero_rate (V₀ a₀ d₀ b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    firstClusterIntensity V₀ a₀ d₀ 0 b g t = 0 := by
  simp [firstClusterIntensity]

/-- Without mutations the first generation is empty: its law is the point mass at `0`. -/
example (V₀ a₀ d₀ b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    firstGenerationLaw V₀ a₀ d₀ 0 b g t = Measure.dirac 0 := by
  rw [firstGenerationLaw, firstClusterIntensity_zero_rate, compoundPoissonLaw_zero]

/-- Without mutations the first generation is not the point mass at size `1`. -/
example (V₀ a₀ d₀ b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    firstGenerationLaw V₀ a₀ d₀ 0 b g t ≠ Measure.dirac 1 := by
  rw [firstGenerationLaw, firstClusterIntensity_zero_rate, compoundPoissonLaw_zero]
  intro h
  have h1 := congrArg (fun μ : Measure ℕ => μ {1}) h
  simp at h1

/-- Pure-birth clones (`d₀ = 0`) never die out, so the intensity puts no mass on size `0`. -/
theorem firstClusterIntensity_pureBirth_zero (V₀ a₀ u₁ b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    firstClusterIntensity V₀ a₀ 0 u₁ b g t {0} = 0 := by
  have hp : ∀ a r : ℝ, prob a 0 r 0 = 0 := by
    intro a r
    simp only [prob, extinctionProb]
    split_ifs <;> simp_all
  rw [firstClusterIntensity, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp [hp]
  · intro n hn
    simp [hn]

/-- Hence that intensity is not the point mass at `0`. -/
example (V₀ a₀ u₁ b : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    firstClusterIntensity V₀ a₀ 0 u₁ b g t ≠ Measure.dirac 0 := by
  intro h
  have h0 := firstClusterIntensity_pureBirth_zero V₀ a₀ u₁ b g t
  rw [h] at h0
  simp at h0

/-! ### Scales and mean measures -/

/-- At `t = 1` the scale is `e^{-(λ₀ + b)}`. -/
example : firstScale 2 1 1 1 = exp (-2) := by
  norm_num [firstScale]

example : firstScale 2 1 1 1 ≠ 1 := by
  norm_num [firstScale]

example : poissonMeanMeasure 2 (1 / 2) (Ioi 1) = ENNReal.ofReal 2 := by
  rw [poissonMeanMeasure_Ioi (by norm_num) (by norm_num) one_pos]
  simp

/-- The mean measure puts no mass on `(-∞, 0]`. -/
example : poissonMeanMeasure 2 (1 / 2) (Iic 0) = 0 := by
  rw [poissonMeanMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, Ioc_self, Measure.restrict_empty,
    lintegral_zero_measure]

example : poissonMeanMeasure 2 (1 / 2) (Ioi 1) ≠ 0 := by
  rw [poissonMeanMeasure_Ioi (by norm_num) (by norm_num) one_pos]
  simp

/-! ### Theorem 1 for the uniform density -/

/-- The uniform increment density on `[0, 1]`. -/
local notation "unif" => Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℝ)

theorem unif_measurable : Measurable unif :=
  measurable_one.indicator measurableSet_Icc

theorem unif_bounds : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ unif x ∧ unif x ≤ 1 := by
  intro x hx
  simp [indicator_of_mem hx]

theorem unif_continuousWithinAt : ContinuousWithinAt unif (Iic 1) 1 := by
  refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsLE (zero_lt_one' ℝ)] with x hx
    simp [indicator_of_mem hx]
  · simp

/-- Assumption `(∗)` holds for the uniform density, so Theorem 1 applies. -/
example : Tendsto (fun t : ℝ => 1 * meanFrom 1 unif (fun _ => 1) 1 0 t /
    (1 * 1 * unif 1 / (1 * t) * exp ((0 + 1) * t))) atTop (𝓝 1) :=
  tendsto_meanFrom_one one_pos one_pos one_pos unif_measurable unif_bounds unif_continuousWithinAt
    (by simp)

end DomainsTest.Biology.CancerGenomics.RandomFitnessGenerations
