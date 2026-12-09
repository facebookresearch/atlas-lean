/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Bounds.Basic

/-! # Integrate-and-fire model of HPA pulsatility -/

@[expose] public section

namespace WantedExt.Biology.IntegrateAndFireHPAWanted

/-- Rates, basal secretion, delay, threshold, feedback and CRH parameters; time is in minutes. -/
structure Parameters where
  k_c : ℝ
  k_ca : ℝ
  k_a : ℝ
  k_v : ℝ
  k_ah : ℝ
  k_vh : ℝ
  A₀ : ℝ
  V₀ : ℝ
  τ : ℝ
  Δ : ℝ
  F₀ : ℝ
  h_c : ℝ
  k_s : ℝ
  T_r : ℝ
  k_r : ℝ

/-- All rates, basal terms, delay, threshold, feedback constants and CRH parameters are positive. -/
def PositiveParameters (p : Parameters) : Prop :=
  0 < p.k_c ∧ 0 < p.k_ca ∧ 0 < p.k_a ∧ 0 < p.k_v ∧
  0 < p.k_ah ∧ 0 < p.k_vh ∧ 0 < p.A₀ ∧ 0 < p.V₀ ∧
  0 < p.τ ∧ 0 < p.Δ ∧ 0 < p.F₀ ∧ 0 < p.h_c ∧
  0 < p.k_s ∧ 0 < p.T_r ∧ 0 < p.k_r

/-- ACTH, cortisol, potential, hypothalamic input, CRH, circadian signal and response functions.
`A` supplies the delay history. `firingTimes 0` is the initial time, not a firing;
`none` records the end of a finite schedule. The potential uses its pre-reset value at firings. -/
structure Signals where
  A : ℝ → ℝ
  C : ℝ → ℝ
  V : ℝ → ℝ
  H : ℝ → ℝ
  H_r : ℝ → ℝ
  H_c : ℝ → ℝ
  F_a : ℝ → ℝ
  F_v : ℝ → ℝ
  firingTimes : ℕ → Option ℝ
  circadianPhase : Option ℝ

/-- Positive times other than pituitary firings. -/
def BetweenFirings (x : Signals) (t : ℝ) : Prop :=
  0 < t ∧ ∀ n : ℕ, x.firingTimes (n + 1) ≠ some t

/-- The source's 24-hour circadian simulation signal, with a separate phase shift. -/
noncomputable def simulationCircadian (t_c t : ℝ) : ℝ :=
  (55 : ℝ) / 100 - (45 : ℝ) / 100 * Real.cos ((2 * Real.pi / 1440) * (t - t_c))

/-- Conditions specifying the delayed pituitary integrate-and-fire model. -/
structure ModelConditions (p : Parameters) (x : Signals) : Prop where
  parameters_pos : PositiveParameters p
  acth_nonneg : ∀ t ∈ Set.Ici (-p.τ), 0 ≤ x.A t
  cortisol_nonneg : ∀ t ∈ Set.Ici 0, 0 ≤ x.C t
  potential_domain : ∀ t ∈ Set.Ici 0, x.V t ∈ Set.Icc 0 p.Δ
  initial_potential : x.V 0 ∈ Set.Ico 0 p.Δ
  acth_continuous : ContinuousOn x.A (Set.Ici (-p.τ))
  cortisol_continuous : ContinuousOn x.C (Set.Ici 0)
  potential_continuous : ∀ t ∈ Set.Ici 0,
    (∀ n : ℕ, x.firingTimes (n + 1) ≠ some t) →
      ContinuousWithinAt x.V (Set.Ici 0) t
  initial_time : x.firingTimes 0 = some 0
  next_firing : ∀ n : ℕ,
    match x.firingTimes n, x.firingTimes (n + 1) with
    | none, next => next = none
    | some s, none => ∀ t : ℝ, s < t → x.V t ≠ p.Δ
    | some s, some t => IsLeast {u : ℝ | s < u ∧ x.V u = p.Δ} t
  firing_jump : ∀ (n : ℕ) (t : ℝ), x.firingTimes (n + 1) = some t →
    Filter.Tendsto x.V (nhdsWithin t (Set.Iio t)) (nhds p.Δ) ∧
      Filter.Tendsto x.V (nhdsWithin t (Set.Ioi t)) (nhds 0)
  feedback_decreasing : AntitoneOn x.F_a (Set.Ici 0)
  feedback_formula : ∀ c ∈ Set.Ici 0, x.F_a c = p.F₀ + 1 / (1 + c / p.h_c)
  pulse_shape :
    (∀ v ∈ Set.Icc 0 p.Δ, x.F_v v = Real.exp (-p.k_s * v)) ∨
    (∀ v ∈ Set.Icc 0 p.Δ, x.F_v v = v * Real.exp (-p.k_s * v))
  hypothalamic_nonneg : ∀ t ∈ Set.Ici 0, 0 ≤ x.H t
  input_product : ∀ t ∈ Set.Ici 0, x.H t = x.H_r t * x.H_c t
  crh_formula : ∀ (n : ℕ) (t : ℝ), (n : ℝ) * p.T_r ≤ t →
    t < ((n : ℝ) + 1) * p.T_r →
      x.H_r t = Real.exp (-p.k_r * (t - (n : ℝ) * p.T_r))
  crh_period : ∀ t ∈ Set.Ici 0, x.H_r (t + p.T_r) = x.H_r t
  circadian_nonneg : ∀ t : ℝ, 0 ≤ x.H_c t
  circadian_period : Function.Periodic x.H_c 1440
  circadian_simulation : ∀ t_c : ℝ, x.circadianPhase = some t_c →
    x.H_c = simulationCircadian t_c
  cortisol_equation : ∀ t : ℝ, BetweenFirings x t →
    HasDerivAt x.C (-p.k_c * x.C t + p.k_ca * x.A (t - p.τ)) t
  acth_equation : ∀ t : ℝ, BetweenFirings x t →
    (∀ n : ℕ, t ≠ (n : ℝ) * p.T_r) →
      HasDerivAt x.A
        (-p.k_a * x.A t + (p.A₀ + p.k_ah * x.H t) * x.F_a (x.C t) * x.F_v (x.V t)) t
  potential_equation : ∀ t : ℝ, BetweenFirings x t →
    (∀ n : ℕ, t ≠ (n : ℝ) * p.T_r) →
      HasDerivAt x.V
        (-p.k_v * x.V t + (p.V₀ + p.k_vh * x.H t) * x.F_a (x.C t)) t
  acth_equation_right : ∀ t : ℝ, BetweenFirings x t →
    HasDerivWithinAt x.A
      (-p.k_a * x.A t + (p.A₀ + p.k_ah * x.H t) * x.F_a (x.C t) * x.F_v (x.V t))
      (Set.Ici t) t
  potential_equation_right : ∀ t : ℝ, BetweenFirings x t →
    HasDerivWithinAt x.V
      (-p.k_v * x.V t + (p.V₀ + p.k_vh * x.H t) * x.F_a (x.C t)) (Set.Ici t) t

/-- Define the HPA model by exactly `ModelConditions`: nonnegative ACTH and cortisol,
threshold-bounded corticotroph potential, delayed cortisol synthesis, pituitary feedback,
ACTH pulse shaping, first-threshold-hit firings with reset, and circadian-modulated pulsatile CRH.
Both exponential pulse shapes are allowed. A `circadianPhase` of `some t_c` selects
`H_c = simulationCircadian t_c`; `none` permits any nonnegative 24-hour periodic signal.

Time is measured in minutes, so 24 hours is 1440. ACTH includes an arbitrary continuous,
nonnegative history on `[-τ, 0]`, needed to interpret the delayed term; no particular history
is prescribed. The potential value at a firing is the threshold, and its right limit is zero.
The equations use ordinary derivatives away from the CRH reset times; right derivatives
specify ACTH and potential at those input jumps. No existence, uniqueness or infinite-firing
claim is made.

Source: A. N. Churilov and J. G. Milton, "Modeling pulsativity in the hypothalamic–pituitary–adrenal
hormonal axis", Scientific Reports 12 (2022), 8480, Model, Background, Additional assumptions,
Mathematical formulation, Eqs. (1)–(9), https://doi.org/10.1038/s41598-022-12513-w. -/
public def_wanted integrateAndFireModel :
  { model : Parameters → Signals → Prop //
    ∀ (p : Parameters) (x : Signals), model p x ↔ ModelConditions p x }

end WantedExt.Biology.IntegrateAndFireHPAWanted
