/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Selection of the trait with the largest time-averaged growth rate

A phenotypically structured population in a time-periodic environment obeys the nonlocal
selection–mutation equation `∂t n - σ Δn = n (a(t, x) - ρ(t))` with `ρ(t) = ∫ n(t, x) dx`.

## Main results

* `WantedExt.Biology.TimeAveragedFittestTraitWanted.selection_of_time_averaged_fittest_trait`:
  without mutation the normalized density concentrates on the unique maximizer of the
  time-averaged growth rate while the population size follows a periodic logistic equation;
  with mutation the population dies out or converges to the periodic principal profile
  according to the sign of the periodic principal eigenvalue, which is negative for small
  mutation rates.

## References

S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.2 (hypotheses), Section 1.3
(Propositions 1–2 and Remark 3) and Section 2, https://doi.org/10.1137/18M1175185.
-/

@[expose] public section

namespace WantedExt.Biology.TimeAveragedFittestTraitWanted

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-- The space `ℝ^d` of phenotypical traits.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.1, problem (1),
https://doi.org/10.1137/18M1175185. -/
abbrev Trait (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The population size `ρ(t) = ∫ n(t, x) dx` of a trait density `n`.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.1, problem (1),
https://doi.org/10.1137/18M1175185. -/
noncomputable def populationSize {d : ℕ} (n : ℝ → Trait d → ℝ) (t : ℝ) : ℝ := ∫ x, n t x

/-- The time average `ā(x) = (1 / T) ∫₀ᵀ a(t, x) dt` of a growth rate over one period.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.2,
https://doi.org/10.1137/18M1175185. -/
noncomputable def timeAverage {d : ℕ} (T : ℝ) (a : ℝ → Trait d → ℝ) (x : Trait d) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, a t x

/-- A forward solution of the selection equation without mutation,
`∂t n = n (a(t, x) - ρ(t))` on `[0, ∞) × ℝ^d` with `ρ(t) = ∫ n(t, x) dx` and `n(0, ·) = n₀`.
Each trait evolves by an ordinary differential equation coupled to the others through the
total size only.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.3, problem (2),
https://doi.org/10.1137/18M1175185. -/
def IsSolutionWithoutMutation {d : ℕ} (a : ℝ → Trait d → ℝ) (n₀ : Trait d → ℝ)
    (n : ℝ → Trait d → ℝ) : Prop :=
  n 0 = n₀ ∧
  (∀ t ∈ Ici (0 : ℝ), Integrable (n t)) ∧
  ∀ (x : Trait d), ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => n s x) (n t x * (a t x - populationSize n t)) (Ici 0) t

/-- A classical forward solution of the selection–mutation equation with mutation rate `σ`,
`∂t n - σ Δn = n (a(t, x) - ρ(t))` on `(0, ∞) × ℝ^d` with `ρ(t) = ∫ n(t, x) dx`, with initial
value `n₀`: `n(0, ·) = n₀` and `∫ |n(t, x) - n₀(x)| dx → 0` as `t → 0⁺`; `n` is nonnegative and
bounded on `[0, τ] × ℝ^d` for every `τ`, and each later time slice is integrable and twice
continuously differentiable, so that its Laplacian and the population size are defined.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.1, problem (1),
https://doi.org/10.1137/18M1175185. -/
def IsSolution {d : ℕ} (σ : ℝ) (a : ℝ → Trait d → ℝ) (n₀ : Trait d → ℝ)
    (n : ℝ → Trait d → ℝ) : Prop :=
  n 0 = n₀ ∧
  Tendsto (fun t => ∫ x, |n t x - n₀ x|) (𝓝[>] 0) (𝓝 0) ∧
  (∀ τ : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) τ, ∀ x : Trait d, 0 ≤ n t x ∧ n t x ≤ C) ∧
  (∀ t ∈ Ioi (0 : ℝ), Integrable (n t) ∧ ContDiff ℝ 2 (n t)) ∧
  ∀ (x : Trait d), ∀ t ∈ Ioi (0 : ℝ),
    HasDerivAt (fun s => n s x)
      (σ * Laplacian.laplacian (n t) x + n t x * (a t x - populationSize n t)) t

/-- A positive `T`-periodic eigenpair `(λ, p)` of the periodic parabolic problem
`∂t p - σ Δp - a(t, x) p = λ p` on `[0, ∞) × ℝ^d`, with `p > 0` and `T`-periodic in time, each
time slice integrable and twice continuously differentiable, so that its Laplacian and the
normalizing integral are defined.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.3, problem (5),
https://doi.org/10.1137/18M1175185. -/
def IsPeriodicEigenpair {d : ℕ} (σ T : ℝ) (a : ℝ → Trait d → ℝ) (lam : ℝ)
    (p : ℝ → Trait d → ℝ) : Prop :=
  (∀ t (x : Trait d), 0 < p t x) ∧
  (∀ x : Trait d, Function.Periodic (fun t => p t x) T) ∧
  (∀ t, Integrable (p t) ∧ ContDiff ℝ 2 (p t)) ∧
  ∀ (x : Trait d), ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s => p s x)
      (σ * Laplacian.laplacian (p t) x + (a t x + lam) * p t x) (Ici 0) t

/-- The normalized profile `P(t, x) = p(t, x) / ∫ p(t, y) dy` of a periodic eigenfunction.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.3, Equation (7),
https://doi.org/10.1137/18M1175185. -/
noncomputable def normalizedProfile {d : ℕ} (p : ℝ → Trait d → ℝ) (t : ℝ) (x : Trait d) : ℝ :=
  p t x / ∫ y, p t y

/-- The growth rate `Q(t) = ∫ a(t, y) p(t, y) dy / ∫ p(t, y) dy` averaged over the normalized
profile of a periodic eigenfunction.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.3, Equation (7),
https://doi.org/10.1137/18M1175185. -/
noncomputable def profileGrowthRate {d : ℕ} (a p : ℝ → Trait d → ℝ) (t : ℝ) : ℝ :=
  (∫ y, a t y * p t y) / ∫ y, p t y

/-- `ϱ` is a positive `T`-periodic solution of the logistic equation `ϱ' = ϱ (b - ϱ)`.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.3, problem (3),
https://doi.org/10.1137/18M1175185. -/
def IsPeriodicLogisticSolution (T : ℝ) (b ϱ : ℝ → ℝ) : Prop :=
  (∀ t, 0 < ϱ t) ∧ Function.Periodic ϱ T ∧ ∀ t, HasDerivAt ϱ (ϱ t * (b t - ϱ t)) t

/-- **Selection of the trait with the largest time-averaged growth rate.** Let the net growth
rate `a(t, x)` be `T`-periodic in time, bounded and `C³` in the trait, let its time average
`ā` attain its maximum at a unique trait `xm` with `ā(xm) > 0`, and let the initial density
satisfy `0 ≤ n₀(x) ≤ exp (C₁ - C₂ ‖x‖)` and `∫ n₀ > 0`. Then, for the nonlocal
selection–mutation equation `∂t n - σ Δn = n (a(t, x) - ρ(t))` with `ρ(t) = ∫ n(t, x) dx`:

* **Without mutation** (`σ = 0`), assume in addition that the Hessian of `ā` at `xm` is
  negative definite, that `a ≤ -δ < 0` outside a ball, that `n₀` and `a` are bounded in
  `W^{3,∞}`, and that `n₀` has positive mass in every ball around `xm`. Then
  `|ρ(t) - ϱ(t)| → 0`, where `ϱ` is a positive `T`-periodic solution of
  `ϱ' = ϱ (a(t, xm) - ϱ)`, and `n(t, ·) / ρ(t)` converges weakly, as measures, to the Dirac
  mass at `xm`: the trait with the largest time-averaged growth rate is selected, while the
  population size keeps oscillating.
* **With mutation** (`σ > 0`), let `(λ, p)` be a positive `T`-periodic eigenpair of
  `∂t p - σ Δp - a p = λ p` with `a + λ ≤ -δ < 0` outside a ball, and let `P` and `Q` be the
  normalized profile and the profile growth rate of `p`. If `λ ≥ 0` the population goes
  extinct, `ρ(t) → 0`; if `λ < 0` then `|ρ(t) - ϱ(t)| → 0` for a positive `T`-periodic
  solution `ϱ` of `ϱ' = ϱ (Q(t) - ϱ)`, and `‖n(t, ·) - ϱ(t) P(t, ·)‖_∞ → 0`.
* For every small enough mutation rate, every such eigenpair has `λ < 0`.

Each regime carries its own extra hypotheses as the antecedent of its clause, since the
source assumes `(H4)`–`(H6)` only without mutation and `(H5σ)` only with mutation.
Conventions: `a` is read as continuous in time, which the time averages and the limiting
logistic equation need and which the source's setting takes for granted; a bound on `n₀` in
`W^{3,∞}` is read as a bound on its derivatives up to order two and on the Lipschitz
constant of its second derivative, and one on `a`, which is `C³` in the trait, as a bound on
its classical derivatives up to order three; with mutation, a solution is classical at
positive times, takes its initial value in `L¹`, and is nonnegative and bounded on each
bounded interval of time, the class in which the source's solution is the only one; weak
convergence as measures is tested against bounded continuous functions, the normalized
densities and their limit being probability measures; and `‖·‖_∞` convergence is written as a
uniform bound eventually in time. The eigenpair is taken as given rather than constructed, so
the statement does not assert that the periodic eigenvalue problem is solvable.

The source states Proposition 1 without the hypothesis that `n₀` has positive mass in every
ball around `xm`; the hypothesis is needed, since without mutation the equation multiplies
`n₀` pointwise by a positive factor, so a datum vanishing near `xm` keeps vanishing there and
its normalization cannot converge to the Dirac mass at `xm`. A datum continuous at `xm` with
`n₀(xm) > 0` satisfies it.

Source: S. Figueroa Iglesias and S. Mirrahimi, "Long time evolutionary dynamics of
phenotypically structured populations in time-periodic environments", SIAM Journal on
Mathematical Analysis 50(5) (2018), 5537–5568, Section 1.2 (hypotheses (H1)–(H6)),
Section 1.3 ((H5σ), Propositions 1–2 and Remark 3) and Section 2,
https://doi.org/10.1137/18M1175185. -/
public theorem_wanted selection_of_time_averaged_fittest_trait {d : ℕ}
    (T : ℝ) (hT : 0 < T) (a : ℝ → Trait d → ℝ) (n₀ : Trait d → ℝ) (xm : Trait d)
    (haperiodic : ∀ x : Trait d, Function.Periodic (fun t => a t x) T)
    (hatime : ∀ x : Trait d, Continuous fun t => a t x)
    (hasmooth : ∀ t, ContDiff ℝ 3 (a t))
    (habounded : ∃ d₀ : ℝ, ∀ t (x : Trait d), |a t x| ≤ d₀)
    (hmaximizer : ∀ x : Trait d, x ≠ xm → timeAverage T a x < timeAverage T a xm)
    (hpositive : 0 < timeAverage T a xm)
    (hdecay : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x : Trait d, 0 ≤ n₀ x ∧ n₀ x ≤ Real.exp (C₁ - C₂ * ‖x‖))
    (hmass : 0 < ∫ x, n₀ x) :
    ((∀ v : Trait d, v ≠ 0 → iteratedFDeriv ℝ 2 (timeAverage T a) xm ![v, v] < 0) →
      (∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ x : Trait d, R₀ ≤ ‖x‖ → a t x ≤ -δ) →
      (ContDiff ℝ 2 n₀ ∧ ∃ M : ℝ, (∀ k ≤ 2, ∀ x : Trait d, ‖iteratedFDeriv ℝ k n₀ x‖ ≤ M) ∧
        ∀ x y : Trait d, ‖iteratedFDeriv ℝ 2 n₀ x - iteratedFDeriv ℝ 2 n₀ y‖ ≤ M * ‖x - y‖) →
      (∃ d₁ : ℝ, ∀ k ≤ 3, ∀ t, ∀ x : Trait d, ‖iteratedFDeriv ℝ k (a t) x‖ ≤ d₁) →
      (∀ r : ℝ, 0 < r → 0 < ∫ x in Metric.ball xm r, n₀ x) →
      ∀ n : ℝ → Trait d → ℝ, IsSolutionWithoutMutation a n₀ n →
        ∃ ϱ : ℝ → ℝ, IsPeriodicLogisticSolution T (fun t => a t xm) ϱ ∧
          Tendsto (fun t => |populationSize n t - ϱ t|) atTop (𝓝 (0 : ℝ)) ∧
          ∀ φ : Trait d →ᵇ ℝ,
            Tendsto (fun t => (∫ x, φ x * n t x) / populationSize n t) atTop (𝓝 (φ xm))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ (lam : ℝ) (p : ℝ → Trait d → ℝ), IsPeriodicEigenpair σ T a lam p →
      (∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ x : Trait d, R₀ ≤ ‖x‖ → a t x + lam ≤ -δ) →
      ∀ n : ℝ → Trait d → ℝ, IsSolution σ a n₀ n →
        (0 ≤ lam → Tendsto (populationSize n) atTop (𝓝 (0 : ℝ))) ∧
        (lam < 0 → ∃ ϱ : ℝ → ℝ, IsPeriodicLogisticSolution T (profileGrowthRate a p) ϱ ∧
          Tendsto (fun t => |populationSize n t - ϱ t|) atTop (𝓝 (0 : ℝ)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x : Trait d,
            |n t x - ϱ t * normalizedProfile p t x| ≤ ε)) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ∈ Ioo (0 : ℝ) σ₀, ∀ (lam : ℝ) (p : ℝ → Trait d → ℝ),
      IsPeriodicEigenpair σ T a lam p →
        (∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧
          ∀ t ∈ Ici (0 : ℝ), ∀ x : Trait d, R₀ ≤ ‖x‖ → a t x + lam ≤ -δ) →
        lam < 0

end WantedExt.Biology.TimeAveragedFittestTraitWanted
