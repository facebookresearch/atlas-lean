/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Control

/-!
# Hamilton–Jacobi limit of log-scale subpopulation sizes

The log-scale exponents of the subpopulation sizes of a birth–death–mutation model on a grid of
the circle `ℝ/ℤ`, with mutation steps of order `1 / log K`, converge in probability, as `K → ∞`,
to the unique Lipschitz viscosity solution of the Hamilton–Jacobi equation
`∂t β = b - d + p * ∫ h, G(h) exp(h ∂x β)`.

## Proof outline

The proof follows the structure of the source's proof of Theorem 2.3, with its own arguments for
the estimates.

* Non-explosion and càdlàg paths: a Lyapunov bound on the total population gives non-explosion
  of the jump–hold chain for every initial population, and interpolated exponents have càdlàg
  paths.
* Uniqueness: a comparison principle for periodic time-dependent Hamilton–Jacobi equations on
  the strip `(0, T) × ℝ` gives uniqueness of the Lipschitz viscosity solution with given initial
  value.
* Compactness and the conditional conclusion: bounds, a trait-Lipschitz bound, a time modulus
  and initial closeness on events of probability tending to one, together with the
  identification of uniform subsequential limits, give convergence in probability.
* Estimates: for each `K`, a discrete-time martingale built from the steps of the jump–hold
  chain controls the difference between the log counts and their compensators
  (Doob's inequality), while the holding clocks control the time change between steps and real
  time. Outside an event of small probability (with independent random initial states handled
  by conditioning on the countably many initial populations), every state visited before the
  horizon is good: counts at least `K^a`, exponents bounded, and trait-Lipschitz exponents. The
  Lipschitz constant propagates through a discrete maximum principle for the compensators,
  replacing the source's coupling argument (its Lemma 3.6) by pathwise monotonicity.
* Identification: at maximizers and minimizers of the interpolated compensators minus a smooth
  test function, the left time derivative of the compensators is the log-count generator, and
  a window/tail decomposition of the mutation sum with Riemann sums of `G(h) e^{h q}` gives the
  sub- and supersolution inequalities in the limit, by a stability argument for viscosity
  solutions.

## References

* N. Champagnat, S. Méléard, S. Mirrahimi and V. C. Tran, "Filling the gap between
  individual-based evolutionary models and Hamilton-Jacobi equations", Journal de l'École
  polytechnique — Mathématiques 10 (2023), 1247–1275, https://doi.org/10.5802/jep.244;
  arXiv:2205.00770, Assumptions 2.1–2.2, Theorem 2.3, Theorems 2.4–2.5. The estimates are
  derived here; the comparison principle, the martingale bounds and the maximum principle are
  proved here rather than taken from the source.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process
open MathlibExt.Analysis.ViscositySolution
open scoped ENNReal NNReal

/-- **Hamilton–Jacobi limit of log-scale subpopulation sizes.** Under Assumptions 2.1
and 2.2, if the interpolated initial exponents converge in probability, uniformly on `ℝ/ℤ`, to
a deterministic continuous function `β₀`, then periodic interpolations of the
birth–death–mutation exponents converge in probability in `D([0,T], C(ℝ/ℤ))` to the unique
Lipschitz viscosity solution of
`∂t β = b - d + p * ∫ h, G(h) exp(h ∂x β)`, with initial value `β₀`, for every `T > 0`.
J1 convergence is written explicitly as vanishing probabilities of `pathEDist` threshold
events, together with almost-sure càdlàg paths. The interpolation binder is fixed at every
point by the displayed periodic formula, not by a convergence assumption.

The index `k` represents `K = k + 2`, omitting only irrelevant small population scales.
Initial populations may be random and are independent of the jump–hold noise for each `K`;
no independence across `K` is assumed. Nonnegative coefficients and the precise two-sided
tail monotonicity are the source's Assumption 2.1. The kernel is evaluated at parent minus
mutant as in the source's drift computations, so the limiting exponential has positive sign;
the source's opposite sign in its model display is not used.

Source: N. Champagnat, S. Méléard, S. Mirrahimi and V. C. Tran, "Filling the gap between
individual-based evolutionary models and Hamilton-Jacobi equations", Journal de l'École
polytechnique — Mathématiques 10 (2023), 1247–1275, https://doi.org/10.5802/jep.244;
arXiv:2205.00770, Assumptions 2.1–2.2 and Theorem 2.3 (Theorems 2.4–2.5 support the proof). -/
theorem tendsto_interpolated_exponents
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ)) (β₀ : C(Trait, ℝ))
    (hcoeff : (∃ L : ℝ≥0, LipschitzWith L b) ∧
      (∃ L : ℝ≥0, LipschitzWith L d) ∧ (∃ L : ℝ≥0, LipschitzWith L p))
    (hnonneg : ∀ x, 0 ≤ b x ∧ 0 ≤ d x ∧ 0 ≤ p x)
    (hsupercritical : ∀ x, d x < b x ∧ 0 < p x)
    (hG : Continuous G ∧ (∀ h, 0 ≤ G h) ∧ (∫ h : ℝ, G h) = 1)
    (hmoments : ∀ a : ℝ, 0 ≤ a → Integrable (fun h => G h * Real.exp (a * |h|)))
    (htails : ∃ R : ℝ, 0 < R ∧ MonotoneOn G (Set.Iic (-R)) ∧
      AntitoneOn G (Set.Ici R))
    (hinitialMeasurable : ∀ k, Measurable (n₀ k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hindependent : ∀ k, IndepFun (n₀ k) (ξ k) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (hsizeMesh : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₂ < a₁ ∧
      (∀ k, ∀ᵐ ω ∂P, ∀ i, ((k + 2 : ℕ) : ℝ) ^ a₁ ≤ (n₀ k ω i : ℝ)) ∧
      Tendsto (fun k => ((k + 2 : ℕ) : ℝ) ^ (-a₂ / 4) / spacing (m k)) atTop (𝓝 0) ∧
      Tendsto (fun k => spacing (m k) * Real.log (k + 2)) atTop (𝓝 0))
    (hdiscreteLip : ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun k => P {ω | ∃ i j : Fin ((m k : ℕ+) : ℕ), i ≠ j ∧
        A < |exponent (k + 2) (n₀ k ω i) - exponent (k + 2) (n₀ k ω j)| /
          dist (trait (m k) i) (trait (m k) j)}) atTop (𝓝 0))
    (hinitial : TendstoInMeasure P (fun k ω => B k ω 0) atTop (fun _ => β₀)) :
    (∀ k, ∀ᵐ ω ∂P, Tendsto
      (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G))
        (n₀ k ω) (ξ k ω)) atTop atTop) ∧
    ∀ T : ℝ, ∀ hT : 0 < T,
      (∀ k, ∀ᵐ ω ∂P, IsCadlag (fun t : Set.Icc (0 : ℝ) T => B k ω t)) ∧
      ∃ β : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
        IsLimitSolution T hT b d p G β₀ β ∧
        (∀ γ : C(Set.Icc (0 : ℝ) T, C(Trait, ℝ)),
          IsLimitSolution T hT b d p G β₀ γ → γ = β) ∧
        (∀ k ε, NullMeasurableSet {ω | ε ≤ pathEDist T (fun t => B k ω t) β} P) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto
          (fun k => P {ω | ε ≤ pathEDist T (fun t => B k ω t) β}) atTop (𝓝 0)) := by
  exact conclusion_of_pathwiseControl Ω P m b d p G n₀ ξ B β₀ hcoeff hG hmoments
    hinitialMeasurable hnoise hinterpolation (fun T hT => Control.pathwiseControl Ω P m b d p G
      n₀ ξ B β₀ hcoeff hnonneg hsupercritical hG hmoments htails hinitialMeasurable hnoise
      hindependent hinterpolation hsizeMesh hdiscreteLip hinitial T hT)

end WantedExt.Biology.HamiltonJacobiLimitWanted
