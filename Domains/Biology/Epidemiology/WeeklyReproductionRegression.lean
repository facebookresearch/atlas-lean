/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Multiplicative regression model of the weekly effective reproduction number

Two cross-immunizing strains `i ∈ {0, 1}` are observed week by week. Only in-season weeks are
modelled: a season runs from epidemiological week 40 through week 20 of the following year,
`season t` is the season that contains week `t`, `t₀(t)` is its first week and
`w(t) = t - t₀(t) + 1` is the week in season. With `y i u ≥ 0` a proxy for the weekly incidence
of strain `i`, the cumulative incidence proxy since the start of the season is
`X_i(t) = ∑_{t₀(t) ≤ u ≤ t} y_i(u)`, a surrogate for depletion of susceptibles. The effective
reproduction number of strain `i` in week `t` is modelled as

`R_i(t) = A_{i, season t} · exp(-β_ii X_i(t)) · exp(-β_ij X_j(t)) · exp(f(w(t)))`, `j ≠ i`,

where `f(w) = ∑_m b_m B_m(w)` is one cubic spline in the week in season, shared by both strains,
with no intercept and `f(1) = 0`. Equivalently
`log R_i(t) = α_{i, season t} - β_ii X_i(t) - β_ij X_j(t) + f(w(t))` with `α = log A`. Both
strains' in-season weeks are fitted jointly by least squares on `log R_i`.

## Main definitions

* `SeasonCalendar`: the in-season weeks, `season`, `t₀` and `w`.
* `cumulativeIncidence`: `X_i(t)`.
* `IsCubicSpline`, `Params`, `Params.IsAdmissible`: the cubic-spline basis, the parameters
  `(α, β, b)` and the normalisation `f(1) = 0`.
* `effectiveReproductionNumber`: the model `R_i(t)`, and `log_effectiveReproductionNumber`, its
  additive form.
* `IsLeastSquaresFit`: the joint least-squares fit on the logarithms of observed reproduction
  numbers.

## References

* S. M. Kissler, C. Tedijanto, E. Goldstein, Y. H. Grad, M. Lipsitch, *Projecting the transmission
  dynamics of SARS-CoV-2 through the postpandemic period*, Science 368 (2020), 860–868,
  <https://doi.org/10.1126/science.abb5793>: the sections on HCoV-OC43 and HCoV-HKU1 and the
  regression and transmission-model fits reported there (the in-season weeks and the spline without
  intercept are in the legend of its Fig. 1).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.WeeklyReproductionRegression

open Real

/-- A calendar of in-season weeks, numbered consecutively, grouped into seasons: `inSeason` is the
set of in-season weeks (week 40 through week 20 of the following year of each season), `season t`
the season containing the in-season week `t`, and `firstWeek t` the first week of that season.
The first week of a season is its earliest in-season week, and a week is not before it. -/
structure SeasonCalendar (σ : Type*) where
  /-- The in-season weeks. -/
  inSeason : Set ℕ
  /-- The season containing a week (used only on in-season weeks). -/
  season : ℕ → σ
  /-- The first week of the season containing a week (used only on in-season weeks). -/
  firstWeek : ℕ → ℕ
  /-- The first week of a season is an in-season week of that season. -/
  firstWeek_mem : ∀ t ∈ inSeason, firstWeek t ∈ inSeason ∧ season (firstWeek t) = season t
  /-- No week of the season of `t` precedes its first week. -/
  firstWeek_min : ∀ t ∈ inSeason, ∀ u ∈ inSeason, season u = season t → firstWeek t ≤ u

/-- The week in season `w(t) = t - t₀(t) + 1` of the week `t`, `1` in the first week of the
season. -/
def SeasonCalendar.weekInSeason {σ : Type*} (c : SeasonCalendar σ) (t : ℕ) : ℕ :=
  t - c.firstWeek t + 1

/-- The cumulative incidence proxy `X_i(t) = ∑_{t₀(t) ≤ u ≤ t} y_i(u)` of strain `i` since the
start of the season of week `t`, where `y i u` is the weekly incidence proxy of strain `i`. -/
def cumulativeIncidence {σ : Type*} (c : SeasonCalendar σ) (y : Fin 2 → ℕ → ℝ) (i : Fin 2)
    (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc (c.firstWeek t) t, y i u

/-- `f` is a **cubic spline** with the knots `k 0 < k 1 < ⋯ < k K` on `[k 0, k K]`: twice
continuously differentiable on `[k 0, k K]` and equal on each `[k m, k (m + 1)]` to a polynomial of
degree at most `3`. -/
def IsCubicSpline {K : ℕ} (k : Fin (K + 1) → ℝ) (f : ℝ → ℝ) : Prop :=
  StrictMono k ∧ ContDiffOn ℝ 2 f (Set.Icc (k 0) (k (Fin.last K))) ∧
    ∀ m : Fin K, ∃ p : Polynomial ℝ, p.natDegree ≤ 3 ∧
      ∀ x ∈ Set.Icc (k m.castSucc) (k m.succ), f x = p.eval x

/-- The parameters of the model with `M` spline coefficients: the log baselines
`α i s = log A_{i,s}` of strain `i` in season `s`, the depletion coefficients `β i j` (`β i i` for
self-immunity, `β i j` for cross-immunity of strain `j` on strain `i`) and the coefficients `b` of
the spline basis. -/
structure Params (σ : Type*) (M : ℕ) where
  /-- The logarithm of the baseline transmissibility `A_{i,s}` of strain `i` in season `s`. -/
  α : Fin 2 → σ → ℝ
  /-- The depletion coefficients `β_{ij}`. -/
  β : Fin 2 → Fin 2 → ℝ
  /-- The coefficients of the spline basis. -/
  b : Fin M → ℝ

/-- The seasonal forcing `f(w) = ∑_m b_m B_m(w)`, a spline in the week in season with the basis
functions `B m`. -/
noncomputable def Params.forcing {σ : Type*} {M : ℕ} (p : Params σ M) (B : Fin M → ℝ → ℝ)
    (w : ℝ) : ℝ :=
  ∑ m, p.b m * B m w

/-- The parameters are **admissible** for the cubic-spline basis `B` on the knots `k` when every
`B m` is a cubic spline and the forcing has no intercept in the sense `f(1) = 0`, so the seasonal
forcing factor is `1` in the first week of a season. -/
def Params.IsAdmissible {σ : Type*} {M K : ℕ} (p : Params σ M) (k : Fin (K + 1) → ℝ)
    (B : Fin M → ℝ → ℝ) : Prop :=
  (∀ m, IsCubicSpline k (B m)) ∧ p.forcing B 1 = 0

/-- The **multiplicative model** of the effective reproduction number of strain `i` in week `t`:
`R_i(t) = A_{i, season t} · exp(-β_ii X_i(t)) · exp(-β_ij X_j(t)) · exp(f(w(t)))` with `j` the other
strain and `A = exp α`. -/
noncomputable def effectiveReproductionNumber {σ : Type*} {M : ℕ} (c : SeasonCalendar σ)
    (B : Fin M → ℝ → ℝ) (p : Params σ M) (y : Fin 2 → ℕ → ℝ) (i : Fin 2) (t : ℕ) : ℝ :=
  exp (p.α i (c.season t)) * exp (-p.β i i * cumulativeIncidence c y i t) *
    exp (-p.β i i.rev * cumulativeIncidence c y i.rev t) *
    exp (p.forcing B (c.weekInSeason t))

/-- **The model is additive on the logarithmic scale:**
`log R_i(t) = α_{i, season t} - β_ii X_i(t) - β_ij X_j(t) + f(w(t))`. -/
theorem log_effectiveReproductionNumber {σ : Type*} {M : ℕ} (c : SeasonCalendar σ)
    (B : Fin M → ℝ → ℝ) (p : Params σ M) (y : Fin 2 → ℕ → ℝ) (i : Fin 2) (t : ℕ) :
    log (effectiveReproductionNumber c B p y i t) =
      p.α i (c.season t) - p.β i i * cumulativeIncidence c y i t -
        p.β i i.rev * cumulativeIncidence c y i.rev t + p.forcing B (c.weekInSeason t) := by
  unfold effectiveReproductionNumber
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_exp, log_exp, log_exp]
  ring

/-- The modelled effective reproduction number is positive. -/
theorem effectiveReproductionNumber_pos {σ : Type*} {M : ℕ} (c : SeasonCalendar σ)
    (B : Fin M → ℝ → ℝ) (p : Params σ M) (y : Fin 2 → ℕ → ℝ) (i : Fin 2) (t : ℕ) :
    0 < effectiveReproductionNumber c B p y i t := by
  unfold effectiveReproductionNumber
  positivity

/-- The sum over both strains and the weeks `weeks` of the squared differences between the
logarithms of the observed reproduction numbers `Robs i t` and the logarithm of the model. -/
noncomputable def sumSquaredLogResiduals {σ : Type*} {M : ℕ} (c : SeasonCalendar σ)
    (B : Fin M → ℝ → ℝ) (y : Fin 2 → ℕ → ℝ) (Robs : Fin 2 → ℕ → ℝ) (weeks : Finset ℕ)
    (p : Params σ M) : ℝ :=
  ∑ i, ∑ t ∈ weeks, (log (Robs i t) - log (effectiveReproductionNumber c B p y i t)) ^ 2

/-- `p` is a **joint least-squares fit** of the model to the observed reproduction numbers
`Robs i t`, which are positive and estimated from the incidence proxies `y` and an assumed serial
interval distribution, on the in-season weeks `weeks` of both strains: the weeks are in-season
weeks, `p` is admissible for the spline basis `B` on the knots `k`, and no admissible parameters
have a smaller sum of squared differences of `log R_i(t)`. The coefficients `β` are not
constrained: that `β_ii` and `β_ij` are positive (self- and cross-immunity) is how the source
reads the fitted values. -/
def IsLeastSquaresFit {σ : Type*} {M K : ℕ} (c : SeasonCalendar σ) (k : Fin (K + 1) → ℝ)
    (B : Fin M → ℝ → ℝ) (y : Fin 2 → ℕ → ℝ) (Robs : Fin 2 → ℕ → ℝ) (weeks : Finset ℕ)
    (p : Params σ M) : Prop :=
  (↑weeks ⊆ c.inSeason) ∧ p.IsAdmissible k B ∧ ∀ q : Params σ M, q.IsAdmissible k B →
    sumSquaredLogResiduals c B y Robs weeks p ≤ sumSquaredLogResiduals c B y Robs weeks q

end Domains.Biology.Epidemiology.WeeklyReproductionRegression
