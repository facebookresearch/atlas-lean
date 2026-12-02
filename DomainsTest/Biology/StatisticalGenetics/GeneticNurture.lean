/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.GeneticNurture
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.GeneticNurture

private theorem uniform_integral {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ((PMF.uniformFintype α).toMeasure)[f] = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  rw [PMF.integral_eq_sum, Finset.mul_sum]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-! ### Four independent fair `±1` haplotype scores

The four scores are pairwise uncorrelated with variance `1`, and `ε = 0`, so the hypotheses of
the regressions hold with `h = 1`. -/

private abbrev Trio := Bool × Bool × Bool × Bool

private noncomputable abbrev μ : Measure Trio := (PMF.uniformFintype Trio).toMeasure

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def tm (x : Trio) : ℝ := sign x.1
private def nm (x : Trio) : ℝ := sign x.2.1
private def tp (x : Trio) : ℝ := sign x.2.2.1
private def np (x : Trio) : ℝ := sign x.2.2.2

private def child (x : Trio) : ℝ := tm x + tp x
private def mother (x : Trio) : ℝ := tm x + nm x
private def father (x : Trio) : ℝ := tp x + np x

private def outcome (δ ηm ηp : ℝ) (x : Trio) : ℝ :=
  δ * child x + ηm * mother x + ηp * father x + 0

private theorem scores_memLp : ∀ i : Fin 4, MemLp (![tm, nm, tp, np] i) 2 μ :=
  fun _ ↦ MemLp.of_discrete

private theorem scores_uncorrelated :
    Pairwise fun i j : Fin 4 ↦ cov[![tm, nm, tp, np] i, ![tm, nm, tp, np] j; μ] = 0 := by
  intro i j hij
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [uniform_integral, Fintype.sum_prod_type, tm, nm, tp, np, sign] <;> norm_num

private theorem scores_variance : ∀ i : Fin 4, Var[![tm, nm, tp, np] i; μ] = 1 := by
  intro i
  rw [variance_eq_sub MemLp.of_discrete]
  fin_cases i <;> simp [uniform_integral, Fintype.sum_prod_type, tm, nm, tp, np, sign] <;> norm_num

private theorem zero_uncorrelated :
    ∀ i : Fin 4, cov[fun _ : Trio ↦ (0 : ℝ), ![tm, nm, tp, np] i; μ] = 0 :=
  fun _ ↦ covariance_const_left 0

/-- The partial-control clause of the theorem for these scores. -/
private theorem partial_maternal (δ ηm ηp a : ℝ) (b : Fin 2 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * mother x)) ^ 2 ∂μ)
        Set.univ (a, b) ↔
      ((1 : ℝ) = 0 ∨ b = ![δ + 2 / 3 * ηp, ηm - 1 / 3 * ηp]) ∧
        a = μ[outcome δ ηm ηp] - (b 0 * μ[child] + b 1 * μ[mother]) :=
  ((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp)
    (Np := np) (C := child) (Pm := mother) (Pp := father) (ε := fun _ ↦ 0)
    (Y := outcome δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.1 1
    scores_memLp (memLp_const 0) scores_uncorrelated scores_variance zero_uncorrelated).2.2.1 a b

-- The least-squares coefficients on `(C, Pm)` are `(δ + 2/3 * ηp, ηm - 1/3 * ηp)`, with
-- intercept `0`, as every score has mean `0`.
example (δ ηm ηp : ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * mother x)) ^ 2 ∂μ)
      Set.univ (0, ![δ + 2 / 3 * ηp, ηm - 1 / 3 * ηp]) := by
  rw [partial_maternal]
  refine ⟨Or.inr rfl, ?_⟩
  simp [uniform_integral, Fintype.sum_prod_type, outcome, child, mother, father, tm, nm, tp, np,
    sign]
  ring

-- Partial control is biased: with `ηp ≠ 0`, the true effects `(δ, ηm)` are not least-squares
-- coefficients on `(C, Pm)`, whatever the intercept.
example (δ ηm ηp a : ℝ) (hηp : ηp ≠ 0) :
    ¬ IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * mother x)) ^ 2 ∂μ)
      Set.univ (a, ![δ, ηm]) := by
  rw [partial_maternal]
  rintro ⟨hb | hb, -⟩
  · norm_num at hb
  · have h1 := congrFun hb 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact hηp (by linarith)

-- Direct enumeration of the sixteen equally likely outcomes, without the theorem: with `δ = 1`,
-- `ηm = 0` and `ηp = 3`, the expected squared residual on `(C, Pm)` is the quadratic below,
-- minimized at `a = 0`, `b₀ = 3 = δ + 2/3 * ηp` and `b₁ = -1 = ηm - 1/3 * ηp`.
example (a b₀ b₁ : ℝ) :
    ∫ x, (outcome 1 0 3 x - a - (b₀ * child x + b₁ * mother x)) ^ 2 ∂μ =
      a ^ 2 + (1 - b₀ - b₁) ^ 2 + b₁ ^ 2 + (4 - b₀) ^ 2 + 9 := by
  simp only [uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [outcome, child, mother, father, tm, nm, tp, np, sign]
  ring

/-! ### Constant scores: `h = 0`

On a one-point space every score is constant, so `h = 0`, and every slope vector of the
virtual-parent regression is a minimizer with the matching intercept. -/

example (δ ηm ηp : ℝ) (b : Fin 4 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 4 → ℝ) ↦
        ∫ _ : Unit, (δ * 2 + ηm * 2 + ηp * 2 - p.1 - (p.2 0 + p.2 1 + p.2 2 + p.2 3)) ^ 2
          ∂(Measure.dirac ()))
      Set.univ (δ * 2 + ηm * 2 + ηp * 2 - (b 0 + b 1 + b 2 + b 3), b) := by
  have key := ((transmitted_nontransmitted_pgs_regression (μ := Measure.dirac ())
    (Tm := fun _ : Unit ↦ (1 : ℝ)) (Nm := fun _ ↦ 1) (Tp := fun _ ↦ 1) (Np := fun _ ↦ 1)
    (C := fun _ ↦ 2) (Pm := fun _ ↦ 2) (Pp := fun _ ↦ 2) (ε := fun _ ↦ 0)
    (Y := fun _ ↦ δ * 2 + ηm * 2 + ηp * 2 + 0) (δ := δ) (ηm := ηm) (ηp := ηp)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ rfl)).2.1 0
    (fun i ↦ by fin_cases i <;> exact memLp_const 1) (memLp_const 0)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> exact covariance_const_left 1)
    (fun _ ↦ variance_dirac ()) (fun _ ↦ covariance_const_left 0)).1
    (δ * 2 + ηm * 2 + ηp * 2 - (b 0 + b 1 + b 2 + b 3)) b
  simpa using key.mpr ⟨Or.inl rfl, by simp⟩

/-! ### Segregation without identical distribution

The independence of the transmitted and non-transmitted scores needs the two haplotype scores to
be identically distributed. With constant scores `0` and `1`, which are independent but not
identically distributed, and a fair segregation indicator, the non-transmitted score is
`1 - T`, so the two scores are dependent. -/

private noncomputable abbrev ν : Measure Bool := (PMF.uniformFintype Bool).toMeasure

example : ¬ (fun b : Bool ↦ if b then (0 : ℝ) else 1) ⟂ᵢ[ν] fun b ↦ if b then (1 : ℝ) else 0 := by
  intro h
  have hT : (fun b : Bool ↦ if b then (0 : ℝ) else 1) ⁻¹' {0} = {true} := by
    ext b
    cases b <;> simp
  have hN : (fun b : Bool ↦ if b then (1 : ℝ) else 0) ⁻¹' {0} = {false} := by
    ext b
    cases b <;> simp
  have hmul := h.measure_inter_preimage_eq_mul {0} {0} (measurableSet_singleton 0)
    (measurableSet_singleton 0)
  rw [hT, hN, Set.singleton_inter_eq_empty.mpr (by simp), measure_empty,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hmul
  simp at hmul
