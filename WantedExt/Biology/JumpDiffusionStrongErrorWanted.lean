/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Analysis.Asymptotics.Theta

@[expose] public section

namespace WantedExt.Biology.JumpDiffusionStrongErrorWanted

open MeasureTheory ProbabilityTheory Set Filter
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNLLN (reactionVector l1Norm)
open scoped NNReal ENNReal BigOperators

/-- The reaction-rate exponent `γ + β k + ν⁻ k · α`. -/
noncomputable def reactionExponent {S R : Type*} [Fintype S]
    (G : ReactionNetwork S R) (α : S → ℝ≥0) (β : R → ℝ) (γ : ℝ) (k : R) : ℝ :=
  γ + β k + ∑ i, (G.src k i : ℝ) * α i

/-- The stoichiometric vector in species units `N ^ α i`. -/
noncomputable def rescaledReaction {S R : Type*} (G : ReactionNetwork S R)
    (α : S → ℝ≥0) (N : ℕ) (k : R) : S → ℝ :=
  fun i => reactionVector G k i / (N : ℝ) ^ (α i : ℝ)

/-- Integrated propensity in the internal time of a unit-rate reaction clock.
For positive `N`, nonnegative times and interval-integrable propensities,
`toNNReal` does not change the value. -/
noncomputable def internalTime {S R Ω : Type*} (N : ℕ) (ρ : R → ℝ)
    (rate : R → (S → ℝ) → ℝ≥0) (Y : ℝ → Ω → S → ℝ) (k : R) (t : ℝ)
    (ω : Ω) : ℝ≥0 :=
  Real.toNNReal ((N : ℝ) ^ ρ k * ∫ s in (0 : ℝ)..t, (rate k (Y s ω) : ℝ))

/-- Distance between a centred Poisson clock and its Brownian coupling. -/
noncomputable def couplingError {Ω : Type*} (ξ : ℝ≥0 → Ω → ℕ)
    (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  |(ξ u ω : ℝ) - (u : ℝ) - W u ω|

/-- The KMT tail estimate on `[0, δ n]`. The existential event is exactly the event
that the supremum of the coupling error exceeds `C log n + x`. -/
def HasKMTTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℕ) (W : ℝ≥0 → Ω → ℝ) (δ κ C K θ : ℝ) : Prop :=
  ∀ n : ℝ, 2 ≤ n → ∀ x : ℝ, 0 ≤ x →
    MeasurableSet {ω | ∃ u : ℝ≥0, (u : ℝ) ≤ δ * n ∧
      C * Real.log n + x < couplingError ξ W u ω} ∧
    P {ω | ∃ u : ℝ≥0, (u : ℝ) ≤ δ * n ∧
      C * Real.log n + x < couplingError ξ W u ω} ≤
      ENNReal.ofReal (K / n ^ κ * Real.exp (-θ * x))

/-- A single KMT coupling, with constants uniform in the internal horizon parameter `n`.
The Brownian law is specified separately by `IsBrownianReal`. -/
def IsKMTCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → ℕ) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ≥0,
    couplingError ξ W u ω ≤ A * Real.log (max 2 (u : ℝ))) ∧
  (∀ δ : ℝ, 0 < δ → ∀ κ : ℝ, 0 < κ →
    ∃ C K θ : ℝ, 0 < C ∧ 0 < K ∧ 0 < θ ∧ HasKMTTail P ξ W δ κ C K θ)

/-- Exact and hybrid random time-change equations with the same initial condition and
the same retained Poisson clocks. Measurability and integrability make the clocks and
expected error genuine Lebesgue integrals. -/
structure IsTimeChangePair {S R Ω : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    [MeasurableSpace Ω] (P : Measure Ω) (G : ReactionNetwork S R) (α : S → ℝ≥0)
    (ρ : R → ℝ) (rate : R → (S → ℝ) → ℝ≥0) (fast : R)
    (ξ : R → ℝ≥0 → Ω → ℕ) (W : ℝ≥0 → Ω → ℝ)
    (X Z : ℕ → ℝ → Ω → S → ℝ) (T : ℝ) : Prop where
  /-- Joint measurability in physical time and outcome. -/
  measurable : ∀ N, 2 ≤ N →
    Measurable (fun p : ℝ × Ω => X N p.1 p.2) ∧
    Measurable (fun p : ℝ × Ω => Z N p.1 p.2)
  /-- Measurable sample paths and well-defined integrated propensities. -/
  paths : ∀ N, 2 ≤ N → ∀ᵐ ω ∂P,
    Measurable (fun t => X N t ω) ∧ Measurable (fun t => Z N t ω) ∧
    ∀ k t, t ∈ Icc 0 T →
      IntervalIntegrable (fun s => (rate k (X N s ω) : ℝ)) volume 0 t ∧
      IntervalIntegrable (fun s => (rate k (Z N s ω) : ℝ)) volume 0 t
  /-- The exact process driven by every Poisson clock. -/
  exact_eq : ∀ N, 2 ≤ N → ∀ᵐ ω ∂P, ∀ t, t ∈ Icc 0 T → ∀ i,
    X N t ω i = X N 0 ω i + ∑ k,
      (ξ k (internalTime N ρ rate (X N) k t ω) ω : ℝ) * rescaledReaction G α N k i
  /-- The distinguished clock is replaced by its mean and Brownian fluctuation. -/
  hybrid_eq : ∀ N, 2 ≤ N → ∀ᵐ ω ∂P, ∀ t, t ∈ Icc 0 T → ∀ i,
    Z N t ω i = X N 0 ω i +
      ((internalTime N ρ rate (Z N) fast t ω : ℝ) +
        W (internalTime N ρ rate (Z N) fast t ω) ω) * rescaledReaction G α N fast i +
      ∑ k ∈ Finset.univ.erase fast,
        (ξ k (internalTime N ρ rate (Z N) k t ω) ω : ℝ) * rescaledReaction G α N k i
  /-- Integrability of the distance whose expectation is estimated. -/
  integrable_error : ∀ N, 2 ≤ N → ∀ t, t ∈ Icc 0 T →
    Integrable (fun ω => l1Norm (X N t ω - Z N t ω)) P
  /-- Time integrability for the integral form of Gronwall's inequality. -/
  integrable_mean : ∀ N, 2 ≤ N →
    IntegrableOn (fun t => ∫ ω, l1Norm (X N t ω - Z N t ω) ∂P) (Icc 0 T)

/-- **Strong error bound for a multiscale jump-diffusion approximation.** For a finite
reaction network, bounded Lipschitz propensities and a selected fast reaction, replace
its unit Poisson clock by its mean plus a KMT-coupled standard Brownian motion.
The supremum over `0 ≤ t ≤ T` of the expected ℓ¹ distance is bounded by
`C_N * (C' * log (N ^ ρ_fast) / N ^ m + K'' / N ^ (2 * ρ_fast + m))`, where
`C_N = exp (T * ∑ k, N ^ ρ_k * |ν_k^N|₁ * L_k +
2 * T * N ^ ρ_fast * L_fast * |ν_fast^N|₁)`.
The constants are chosen before `N`, with `C' = C_KMT` and `K'' = K / θ`,
and also satisfy the KMT tail estimate at `δ = λ̄_fast * T`, `κ = 2`.
The implicit fixed jump-size coefficient in the big-O assumption is absorbed by
enlarging the chosen KMT constants; the estimate therefore holds for sufficiently
large `N`, without a coefficient-one normalization of the jump size.

The finite positive horizon, positive fast exponent, measurable/integrable model,
right-continuous Poisson paths, martingale filtrations and stopping-time internal
clocks make explicit the conditions needed for the source's optional-sampling identity.
The Brownian process is independent of the joint family of retained clocks, and is
coupled with the selected clock. The distinguished reaction is arbitrary.

Source: Arnab Ganguly, Derya Altintan and Heinz Koeppl,
"Jump-Diffusion Approximation of Stochastic Reaction Dynamics: Error Bounds and Algorithms",
Multiscale Modeling & Simulation 13 (2015), 1390–1419,
https://doi.org/10.1137/140983471; arXiv:1409.4303 (2014), Section 2 and Lemma 2.2,
https://doi.org/10.48550/arXiv.1409.4303. -/
theorem_wanted strong_error_bound {S R Ω : Type*} [Fintype S] [Fintype R]
    [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : ReactionNetwork S R)
    (α : S → ℝ≥0) (β : R → ℝ) (γ : ℝ) (ρ : R → ℝ)
    (hρ : ∀ k, ρ k = reactionExponent G α β γ k)
    (rate : R → (S → ℝ) → ℝ≥0) (L rateBound : R → ℝ≥0)
    (hbounded : ∀ k x, rate k x ≤ rateBound k)
    (hlipschitz : ∀ k x y, |(rate k x : ℝ) - rate k y| ≤ (L k : ℝ) * l1Norm (x - y))
    (fast : R) (hfast : 0 < ρ fast) (hbar : 0 < rateBound fast)
    (m T : ℝ) (hT : 0 < T)
    (hjump : Asymptotics.IsBigO atTop
      (fun N : ℕ => l1Norm (rescaledReaction G α N fast))
      (fun N : ℕ => (N : ℝ) ^ (-m)))
    (hscale : Asymptotics.IsTheta atTop (fun N : ℕ => (N : ℝ) ^ (-m))
      (fun N : ℕ => ∑ i ∈ Finset.univ.filter (fun i => reactionVector G fast i ≠ 0),
        (N : ℝ) ^ (-(α i : ℝ))))
    (ξ : R → ℝ≥0 → Ω → ℕ) (hpoisson : ∀ k, IsPoissonProcess (ξ k) 1 P)
    (hindependent : iIndepFun (fun k ω => fun u => ξ k u ω) P)
    (W : ℝ≥0 → Ω → ℝ) (hbrownian : IsBrownianReal W P)
    (hslow : IndepFun (fun ω u => W u ω)
      (fun ω (k : {k : R // k ≠ fast}) u => ξ k.val u ω) P)
    (hkmt : IsKMTCoupling P (ξ fast) W)
    (ℱ : R → Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hmartingale : ∀ k, Martingale (fun u ω => (ξ k u ω : ℝ) - (u : ℝ)) (ℱ k) P)
    (hright : ∀ k, ∀ᵐ ω ∂P, ∀ u,
      ContinuousWithinAt (fun v => (ξ k v ω : ℝ)) (Ici u) u)
    (X Z : ℕ → ℝ → Ω → S → ℝ)
    (hmodel : IsTimeChangePair P G α ρ rate fast ξ W X Z T)
    (hstopping : ∀ N, 2 ≤ N → ∀ k t, t ∈ Icc 0 T →
      IsStoppingTime (ℱ k) (fun ω => (internalTime N ρ rate (X N) k t ω : WithTop ℝ≥0)) ∧
      IsStoppingTime (ℱ k) (fun ω => (internalTime N ρ rate (Z N) k t ω : WithTop ℝ≥0))) :
    ∃ C_KMT K θ : ℝ, 0 < C_KMT ∧ 0 < K ∧ 0 < θ ∧
      HasKMTTail P (ξ fast) W ((rateBound fast : ℝ) * T) 2 C_KMT K θ ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        BddAbove ((fun t => ∫ ω, l1Norm (X N t ω - Z N t ω) ∂P) '' Icc 0 T) ∧
        sSup ((fun t => ∫ ω, l1Norm (X N t ω - Z N t ω) ∂P) '' Icc 0 T) ≤
          Real.exp (T * (∑ k, (N : ℝ) ^ ρ k * l1Norm (rescaledReaction G α N k) * L k) +
            2 * T * (N : ℝ) ^ ρ fast * L fast * l1Norm (rescaledReaction G α N fast)) *
          (C_KMT * Real.log ((N : ℝ) ^ ρ fast) / (N : ℝ) ^ m +
            (K / θ) / (N : ℝ) ^ (2 * ρ fast + m))

end WantedExt.Biology.JumpDiffusionStrongErrorWanted
