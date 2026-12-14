/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Actuarial.LundbergStockInvestment
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Process.LocalProperty

/-!
# Ruin with investment and proportional reinsurance: the model

A classical risk process whose insurer invests in a stock following a geometric Brownian
motion and buys proportional reinsurance: the claim times, the retained part of each claim, the
reinsurance premium paid, the controlled surplus, the strategies, the survival probabilities
under a strategy and over all strategies, and the Hamilton–Jacobi–Bellman equation of the
optimisation problem. The verification theorem is the target statement
`ruin_minimization_by_investment_and_reinsurance` in
`WantedExt.Economics.InvestmentReinsuranceRuinWanted`.

The compound-Poisson reserve and the investment part of the surplus are those of
`Actuarial.LundbergStockInvestment`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Sections 1 and 2, pp. 890–894.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Actuarial.InvestmentReinsuranceRuin

open Actuarial.LundbergStockInvestment

/-- **Claim times.**
The time of claim `i`, counting from `0`, is the infimum of the times `t` with
`i + 1 ≤ N t ω`, and `0` if there is no such time.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 890 (the claim times `T_i`). -/
noncomputable def claimTime {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf {t | i + 1 ≤ N t ω}

/-- **Retained part of a claim.**
Under the retention process `b`, the insurer pays `b (claimTime N i ω) ω * X i ω` of claim `i`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891 (the insurer pays `b_t Y` of a claim `Y` occurring at time `t`). -/
noncomputable def retainedClaim {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (b : ℝ≥0 → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  b (claimTime N i ω) ω * X i ω

/-- **Reinsurance premium paid by time `t`.**
For a reinsurance premium rate `cb : ℝ → ℝ≥0∞`, which may take the value `∞`, and a retention
process `b`, this is the extended nonnegative real `∫₀ᵗ cb (b s) ds`, integrated over `(0, t]`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891 (the premium rate `c(b_t)` paid for the retention `b_t`). -/
noncomputable def reinsurancePremiumPaid {Ω : Type*} (cb : ℝ → ℝ≥0∞) (b : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc (0 : ℝ) t, cb (b s.toNNReal ω)

/-- **Surplus under investment and proportional reinsurance.**
For an investment process `A`, a retention process `b`, a premium rate `c`, a reinsurance
premium rate `cb`, parameters `μ` and `σ` of the stock and an initial capital `u`, the surplus
at time `t` is the extended real
`u + c t + μ ∫₀ᵗ A ds + σ ∫₀ᵗ A dW - ∑_{i < N t} b(T_i) X i - ∫₀ᵗ cb (b s) ds`,
where `T_i = claimTime N i ω`, the Brownian integral is `localBrownianIntegral`, and the last
term is `reinsurancePremiumPaid`, so that the surplus is `-∞` once that premium is infinite. The
first five terms are `investedReserve` with the retained claims in place of the claims.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891 (the surplus solving `dX_t = (c - c(b_t) + μ A_t) dt + σ A_t dW_t - b_t dS_t`,
`X_0 = u`, for the aggregate claims `S_t = ∑_{i ≤ N_t} Y_i`). -/
noncomputable def surplus {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W A b : ℝ≥0 → Ω → ℝ) (c μ σ u : ℝ) (cb : ℝ → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : EReal :=
  (investedReserve P F N (retainedClaim N X b) W A c μ σ u t ω : EReal) -
    (reinsurancePremiumPaid cb b t ω : EReal)

/-- **Investment and reinsurance strategies.**
A strategy is a pair `(A, b)` of processes that are strongly predictable for `F`, where the
investment `A` is locally bounded, that is, bounded after stopping along a localizing sequence
of `F`-stopping times for `P`, and the retention `b` takes values in `[0, 1]`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891. -/
def IsStrategy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (A b : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable F A ∧ IsStronglyPredictable F b ∧
    Locally (fun Y : ℝ≥0 → Ω → ℝ ↦ ∃ M : ℝ, ∀ t ω, |Y t ω| ≤ M) F A P ∧
    ∀ t ω, b t ω ∈ Set.Icc (0 : ℝ) 1

/-- **Survival probability under a strategy.**
The probability that the surplus is nonnegative at every time, that is, that the ruin time
`inf {t ≥ 0 | X_t < 0}` is infinite.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891 (`δ^{Ab}(u) = 1 - ψ^{Ab}(u)`). -/
noncomputable def survivalProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W A b : ℝ≥0 → Ω → ℝ) (c μ σ u : ℝ) (cb : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  P {ω | ∀ t : ℝ≥0, 0 ≤ surplus P F N X W A b c μ σ u cb t ω}

/-- **Optimal survival probability.**
The supremum of `survivalProbability` over the strategies `(A, b)` satisfying `IsStrategy P F`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 1, p. 891 (the value function `δ(u) = sup_{A,b} δ^{Ab}(u)`). -/
noncomputable def optimalSurvival {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (c μ σ u : ℝ) (cb : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ p : {p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) // IsStrategy P F p.1 p.2},
    survivalProbability P F N X W p.1.1 p.1.2 c μ σ u cb

/-- **Bracket of the Hamilton–Jacobi–Bellman equation.**
For `f : ℝ → ℝ`, a retention level `b` and an investment amount `A`, this is
`σ² A² f''(u) / 2 + (c - cb b + μ A) f'(u) + λ (E[f(u - b X 0)] - f(u))`, with `f'` and `f''`
given by `deriv`, the expectation under `P`, and `cb b` entering through `ENNReal.toReal`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 2, (1), p. 892. -/
noncomputable def hjbBracket {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (lam c μ σ : ℝ) (cb : ℝ → ℝ≥0∞) (f : ℝ → ℝ) (u b A : ℝ) : ℝ :=
  σ ^ 2 * A ^ 2 / 2 * deriv (deriv f) u + (c - (cb b).toReal + μ * A) * deriv f u +
    lam * ((∫ ω, f (u - b * X 0 ω) ∂P) - f u)

/-- **Left-hand side of the Hamilton–Jacobi–Bellman equation.**
The supremum, in the extended reals, of `hjbBracket` over the retention levels `b ∈ [0, 1]` with
`cb b < ∞` and the investment amounts `A ≥ 0`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 2, (1), p. 892, with the supremum over `b` restricted to the `b` with `c(b) < ∞`. -/
noncomputable def hjbValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (lam c μ σ : ℝ) (cb : ℝ → ℝ≥0∞) (f : ℝ → ℝ) (u : ℝ) : EReal :=
  ⨆ (b : ℝ) (_ : b ∈ Set.Icc (0 : ℝ) 1) (_ : cb b ≠ ⊤) (A : ℝ) (_ : 0 ≤ A),
    (hjbBracket P X lam c μ σ cb f u b A : EReal)

/-- **Increasing solutions of the Hamilton–Jacobi–Bellman equation.**
`f : ℝ → ℝ` is `0` on `(-∞, 0)`, nonnegative, strictly increasing and continuous on `[0, ∞)`,
twice continuously differentiable on `(0, ∞)`, and `hjbValue` vanishes at every `u > 0`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 2, (1), p. 892, and Theorem 1, p. 896, with `f` twice continuously differentiable on
`(0, ∞)`, as p. 895's `f″(0+) = -∞` requires. -/
def IsHJBSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (lam c μ σ : ℝ) (cb : ℝ → ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  (∀ x < 0, f x = 0) ∧ (∀ x, 0 ≤ x → 0 ≤ f x) ∧ StrictMonoOn f (Set.Ici 0) ∧
    ContinuousOn f (Set.Ici 0) ∧ ContDiffOn ℝ 2 f (Set.Ioi 0) ∧
    ∀ u, 0 < u → hjbValue P X lam c μ σ cb f u = 0

/-- **Optimal investment as a function of the surplus.**
`A*(x) = -μ f'(x) / (σ² f''(x))`, with `f'` and `f''` given by `deriv`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Section 2, (2), p. 894. -/
noncomputable def optimalInvestment (μ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(μ * deriv f x) / (σ ^ 2 * deriv (deriv f) x)

end Actuarial.InvestmentReinsuranceRuin
