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
open MathlibExt.Probability.Statistics.LinearModel (posDef_covariance_matrix_iff)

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

/-- The maternal partial-control clause of the theorem for these scores. -/
private theorem partial_maternal (δ ηm ηp a : ℝ) (b : Fin 2 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * mother x)) ^ 2 ∂μ)
        Set.univ (a, b) ↔
      ((1 : ℝ) = 0 ∨ b = ![δ + 2 / 3 * ηp, ηm - 1 / 3 * ηp]) ∧
        a = μ[outcome δ ηm ηp] - (b 0 * μ[child] + b 1 * μ[mother]) :=
  ((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp)
    (Np := np) (C := child) (Pm := mother) (Pp := father) (ε := fun _ ↦ 0)
    (Y := outcome δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.2.2.1 1
    scores_memLp (memLp_const 0) scores_uncorrelated scores_variance zero_uncorrelated).1 a b

/-- The paternal partial-control clause of the theorem for these scores. -/
private theorem partial_paternal (δ ηm ηp a : ℝ) (b : Fin 2 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * father x)) ^ 2 ∂μ)
        Set.univ (a, b) ↔
      ((1 : ℝ) = 0 ∨ b = ![δ + 2 / 3 * ηm, ηp - 1 / 3 * ηm]) ∧
        a = μ[outcome δ ηm ηp] - (b 0 * μ[child] + b 1 * μ[father]) :=
  ((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp)
    (Np := np) (C := child) (Pm := mother) (Pp := father) (ε := fun _ ↦ 0)
    (Y := outcome δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.2.2.1 1
    scores_memLp (memLp_const 0) scores_uncorrelated scores_variance zero_uncorrelated).2 a b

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

-- The least-squares coefficients on `(C, Pp)` are `(δ + 2/3 * ηm, ηp - 1/3 * ηm)`, with
-- intercept `0`.
example (δ ηm ηp : ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 - (p.2 0 * child x + p.2 1 * father x)) ^ 2 ∂μ)
      Set.univ (0, ![δ + 2 / 3 * ηm, ηp - 1 / 3 * ηm]) := by
  rw [partial_paternal]
  refine ⟨Or.inr rfl, ?_⟩
  simp [uniform_integral, Fintype.sum_prod_type, outcome, child, mother, father, tm, nm, tp, np,
    sign]
  ring

/-- The covariance matrix of `(C, Pm, Pp)` is positive definite: the variance of
`d 0 * C + d 1 * Pm + d 2 * Pp` is `(d 0 + d 1)² + (d 1)² + (d 0 + d 2)² + (d 2)²`. -/
private theorem child_parents_posDef :
    (Matrix.of fun i j ↦
      cov[![child, mother, father] i, ![child, mother, father] j; μ]).PosDef := by
  rw [posDef_covariance_matrix_iff fun _ ↦ MemLp.of_discrete]
  intro d hd
  have hv : Var[fun x ↦ ∑ i, d i * ![child, mother, father] i x; μ] =
      (d 0 + d 1) ^ 2 + d 1 ^ 2 + (d 0 + d 2) ^ 2 + d 2 ^ 2 := by
    rw [variance_eq_sub MemLp.of_discrete]
    simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_three, child, mother, father, tm,
      nm, tp, np, sign]
    ring
  rw [hv]
  refine lt_of_le_of_ne (by positivity) fun h ↦ hd ?_
  have h1 : d 1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 1), sq_nonneg (d 1), sq_nonneg (d 0 + d 2), sq_nonneg (d 2)]
  have h2 : d 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 1), sq_nonneg (d 1), sq_nonneg (d 0 + d 2), sq_nonneg (d 2)]
  have h01 : (d 0 + d 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 1), sq_nonneg (d 1), sq_nonneg (d 0 + d 2), sq_nonneg (d 2)]
  simp only [pow_eq_zero_iff two_ne_zero] at h1 h2 h01
  funext i
  fin_cases i <;> simp <;> linarith

-- Full statistical control: the unique least-squares coefficients on `(C, Pm, Pp)` are
-- `(δ, ηm, ηp)`, with intercept `0`.
example (δ ηm ηp a : ℝ) (b : Fin 3 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 3 → ℝ) ↦
        ∫ x, (outcome δ ηm ηp x - p.1 -
          (p.2 0 * child x + p.2 1 * mother x + p.2 2 * father x)) ^ 2 ∂μ) Set.univ (a, b) ↔
      b = ![δ, ηm, ηp] ∧ a = 0 := by
  rw [((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp)
    (Np := np) (C := child) (Pm := mother) (Pp := father) (ε := fun _ ↦ 0)
    (Y := outcome δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.2.1
    (fun _ ↦ MemLp.of_discrete) (memLp_const 0) (fun _ ↦ covariance_const_left 0)).2
    child_parents_posDef a b]
  simp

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
partial-control regression on `(C, Pm)` is a minimizer with the matching intercept. -/

example (δ ηm ηp : ℝ) (b : Fin 2 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ _ : Unit, (δ * 2 + ηm * 2 + ηp * 2 - p.1 - (p.2 0 * 2 + p.2 1 * 2)) ^ 2
          ∂(Measure.dirac ()))
      Set.univ (δ * 2 + ηm * 2 + ηp * 2 - (b 0 * 2 + b 1 * 2), b) := by
  have key := ((transmitted_nontransmitted_pgs_regression (μ := Measure.dirac ())
    (Tm := fun _ : Unit ↦ (1 : ℝ)) (Nm := fun _ ↦ 1) (Tp := fun _ ↦ 1) (Np := fun _ ↦ 1)
    (C := fun _ ↦ 2) (Pm := fun _ ↦ 2) (Pp := fun _ ↦ 2) (ε := fun _ ↦ 0)
    (Y := fun _ ↦ δ * 2 + ηm * 2 + ηp * 2 + 0) (δ := δ) (ηm := ηm) (ηp := ηp)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ rfl)).2.2.2.1 0
    (fun i ↦ by fin_cases i <;> exact memLp_const 1) (memLp_const 0)
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> exact covariance_const_left 1)
    (fun _ ↦ variance_dirac ()) (fun _ ↦ covariance_const_left 0)).1
    (δ * 2 + ηm * 2 + ηp * 2 - (b 0 * 2 + b 1 * 2)) b
  simpa using key.mpr ⟨Or.inl rfl, by simp⟩

/-! ### Correlated scores

Let the father's transmitted score share a component with the mother's: `Tm = s₁`, `Nm = s₂`,
`Tp = s₁ + s₃` and `Np = s₄`, for independent fair signs `s₁, s₂, s₃, s₄`, and `ε = 0`. Then
`Cov(Pm, Pp) = 1`. The virtual-parent and full-control coefficients are still the unique
least-squares ones, while the partial-control coefficients change. -/

private def tp' (x : Trio) : ℝ := sign x.1 + sign x.2.2.1
private def child' (x : Trio) : ℝ := tm x + tp' x
private def father' (x : Trio) : ℝ := tp' x + np x

private def outcome' (δ ηm ηp : ℝ) (x : Trio) : ℝ :=
  δ * child' x + ηm * mother x + ηp * father' x + 0

example : cov[mother, father'; μ] = 1 := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp [uniform_integral, Fintype.sum_prod_type, mother, father', tm, nm, tp', np, sign]
  norm_num

/-- The covariance matrix of the correlated scores is positive definite: the variance of
`∑ i, d i * X i` is `(d 0 + d 2)² + (d 1)² + (d 2)² + (d 3)²`. -/
private theorem scores'_posDef :
    (Matrix.of fun i j ↦ cov[![tm, nm, tp', np] i, ![tm, nm, tp', np] j; μ]).PosDef := by
  rw [posDef_covariance_matrix_iff fun _ ↦ MemLp.of_discrete]
  intro d hd
  have hv : Var[fun x ↦ ∑ i, d i * ![tm, nm, tp', np] i x; μ] =
      (d 0 + d 2) ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 := by
    rw [variance_eq_sub MemLp.of_discrete]
    simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_four, tm, nm, tp', np, sign]
    ring
  rw [hv]
  refine lt_of_le_of_ne (by positivity) fun h ↦ hd ?_
  have h1 : d 1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 2), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
  have h2 : d 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 2), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
  have h3 : d 3 ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 2), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
  have h02 : (d 0 + d 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (d 0 + d 2), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3)]
  simp only [pow_eq_zero_iff two_ne_zero] at h1 h2 h3 h02
  funext i
  fin_cases i <;> simp <;> linarith

/-- The covariance matrix of `(C, Pm, Pp)` for the correlated scores is positive definite: the
variance of `d 0 * C + d 1 * Pm + d 2 * Pp` is
`(2 * d 0 + d 1 + d 2)² + (d 1)² + (d 0 + d 2)² + (d 2)²`. -/
private theorem child_parents'_posDef :
    (Matrix.of fun i j ↦
      cov[![child', mother, father'] i, ![child', mother, father'] j; μ]).PosDef := by
  rw [posDef_covariance_matrix_iff fun _ ↦ MemLp.of_discrete]
  intro d hd
  have hv : Var[fun x ↦ ∑ i, d i * ![child', mother, father'] i x; μ] =
      (2 * d 0 + d 1 + d 2) ^ 2 + d 1 ^ 2 + (d 0 + d 2) ^ 2 + d 2 ^ 2 := by
    rw [variance_eq_sub MemLp.of_discrete]
    simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_three, child', mother, father',
      tm, nm, tp', np, sign]
    ring
  rw [hv]
  refine lt_of_le_of_ne (by positivity) fun h ↦ hd ?_
  have h1 : d 1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * d 0 + d 1 + d 2), sq_nonneg (d 1), sq_nonneg (d 0 + d 2),
      sq_nonneg (d 2)]
  have h2 : d 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * d 0 + d 1 + d 2), sq_nonneg (d 1), sq_nonneg (d 0 + d 2),
      sq_nonneg (d 2)]
  have h02 : (d 0 + d 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * d 0 + d 1 + d 2), sq_nonneg (d 1), sq_nonneg (d 0 + d 2),
      sq_nonneg (d 2)]
  simp only [pow_eq_zero_iff two_ne_zero] at h1 h2 h02
  funext i
  fin_cases i <;> simp <;> linarith

-- Virtual-parent design: the unique least-squares coefficients on `(Tm, Nm, Tp, Np)` are still
-- `(δ + ηm, ηm, δ + ηp, ηp)`, with intercept `0`.
example (δ ηm ηp a : ℝ) (b : Fin 4 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 4 → ℝ) ↦
        ∫ x, (outcome' δ ηm ηp x - p.1 -
          (p.2 0 * tm x + p.2 1 * nm x + p.2 2 * tp' x + p.2 3 * np x)) ^ 2 ∂μ)
        Set.univ (a, b) ↔
      b = ![δ + ηm, ηm, δ + ηp, ηp] ∧ a = 0 := by
  rw [((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp')
    (Np := np) (C := child') (Pm := mother) (Pp := father') (ε := fun _ ↦ 0)
    (Y := outcome' δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.1
    (fun _ ↦ MemLp.of_discrete) (memLp_const 0) (fun _ ↦ covariance_const_left 0)).2
    scores'_posDef a b]
  simp

-- Full statistical control: the unique least-squares coefficients on `(C, Pm, Pp)` are still
-- `(δ, ηm, ηp)`, with intercept `0`.
example (δ ηm ηp a : ℝ) (b : Fin 3 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 3 → ℝ) ↦
        ∫ x, (outcome' δ ηm ηp x - p.1 -
          (p.2 0 * child' x + p.2 1 * mother x + p.2 2 * father' x)) ^ 2 ∂μ) Set.univ (a, b) ↔
      b = ![δ, ηm, ηp] ∧ a = 0 := by
  rw [((transmitted_nontransmitted_pgs_regression (μ := μ) (Tm := tm) (Nm := nm) (Tp := tp')
    (Np := np) (C := child') (Pm := mother) (Pp := father') (ε := fun _ ↦ 0)
    (Y := outcome' δ ηm ηp) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).2.2.1
    (fun _ ↦ MemLp.of_discrete) (memLp_const 0) (fun _ ↦ covariance_const_left 0)).2
    child_parents'_posDef a b]
  simp

/-- Direct enumeration, without the theorem: with `δ = 1`, `ηm = 0` and `ηp = 3`, the expected
squared residual of the correlated model on `(C, Pm)` is this quadratic, minimized at `a = 0`,
`b₀ = 3` and `b₁ = -1/2`. -/
private theorem partial_loss' (a b₀ b₁ : ℝ) :
    ∫ x, (outcome' 1 0 3 x - a - (b₀ * child' x + b₁ * mother x)) ^ 2 ∂μ =
      a ^ 2 + (5 - 2 * b₀ - b₁) ^ 2 + b₁ ^ 2 + (4 - b₀) ^ 2 + 9 := by
  simp only [uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [outcome', child', mother, father', tm, nm, tp', np, sign]
  ring

-- Partial statistical control changes: the random-mating coefficients
-- `(δ + 2/3 * ηp, ηm - 1/3 * ηp) = (3, -1)` are no least-squares fit of the correlated model, as
-- the slopes `(3, -1/2)` have a smaller expected squared residual.
example (a : ℝ) :
    ¬ IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (outcome' 1 0 3 x - p.1 - (p.2 0 * child' x + p.2 1 * mother x)) ^ 2 ∂μ)
      Set.univ (a, ![1 + 2 / 3 * 3, 0 - 1 / 3 * 3]) := by
  intro h
  have hle := isMinOn_univ_iff.mp h (a, ![3, -1 / 2])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  rw [partial_loss', partial_loss'] at hle
  norm_num at hle
  linarith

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
