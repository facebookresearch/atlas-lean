/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Actuarial.InvestmentReinsuranceRuin
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace WantedExt.Economics.InvestmentReinsuranceRuinWanted

open Actuarial.LundbergStockInvestment Actuarial.InvestmentReinsuranceRuin

/-- **Minimizing the ruin probability by investment and proportional reinsurance.**
On a probability space, let `N` be a Poisson process of intensity `λ > 0` with almost surely
right-continuous paths. Let the measurable claims `X i` be independent and identically
distributed, independent of `N`, with a continuous distribution function `G` and `G(0) = 0`.
Let `c > 0`, `μ > 0` and `σ > 0`, and let `W` be a standard Brownian motion independent of
`R(·, 0)`, where `R = reserve N X c`, with `(R(t, 0), W(t))` strongly measurable for each time.
Strategies are taken predictable for `F`, the right-continuous regularization of the natural
filtration of `(R(·, 0), W)`.

The reinsurance premium rate `cb : ℝ → ℝ≥0∞` is decreasing and continuous on `[0, 1]`, with
`cb 1 = 0`, `cb b / (1 - b)` tending to a limit in `(0, ∞]` as `b ↑ 1`, some `b̲ > 0` such that
`cb b > c` for `b ∈ [0, b̲)` and `cb b ≤ c` for `b ∈ [b̲, 1]`, and `cb 0 < ∞` if `E[X 0] = ∞`.

Let `f` satisfy `IsHJBSolution`: `f = 0` on `(-∞, 0)`, `f` is nonnegative, strictly increasing
and continuous on `[0, ∞)`, twice continuously differentiable on `(0, ∞)`, and the supremum
over `b ∈ [0, 1]` with `cb b < ∞` and `A ≥ 0` of
`σ² A² f''(u) / 2 + (c - cb b + μ A) f'(u) + λ (E[f(u - b X 0)] - f(u))` is `0` for `u > 0`.
Then:

* `f` is bounded on `[0, ∞)`;
* `f` has a limit `L` at `∞`, and the optimal survival probability is `f(u) / L` for `u ≥ 0`;
* let `b*(x) ∈ [0, 1]`, with `cb (b*(x)) < ∞`, attain the supremum over `b` for each `x > 0`.
  Then every strategy `(A, b)` with `A_t = A*(X_{t-})` and `b_t = b*(X_{t-})` for its own
  surplus `X` is optimal, where `A*` is `optimalInvestment` and `X_{t-}` is the left limit of
  `X` at `t`. The statement does not assert that such a strategy exists;
* two such solutions with `f(0) = g(0) = 1` agree on `[0, ∞)`.

Source: H. Schmidli, “On minimizing the ruin probability by investment and reinsurance”,
Annals of Applied Probability 12(3):890–907 (2002), https://doi.org/10.1214/aoap/1031863173,
Theorem 1, p. 896, with `f` twice continuously differentiable on `(0, ∞)`, as p. 895's
`f″(0+) = -∞` requires; the model and the assumptions on `c(b)`, Section 1, pp. 890–891; the
Hamilton–Jacobi–Bellman equation (1), p. 892, and `A*`, (2), p. 894. The independence of `W`
from the risk process is used in the proof of Lemma 1, p. 892, but is not stated by the
source. -/
public theorem_wanted ruin_minimization_by_investment_and_reinsurance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℝ≥0 → Ω → ℕ) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (rate : ℝ≥0) (c μ σ : ℝ) (cb : ℝ → ℝ≥0∞) (f : ℝ → ℝ)
    (hRate : 0 < rate) (hc : 0 < c) (hμ : 0 < μ) (hσ : 0 < σ)
    (hN : IsPoissonProcess N rate P)
    (hNright : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s ↦ N s ω) (Set.Ici t) t)
    (hXmeas : ∀ i, Measurable (X i))
    (hXind : iIndepFun X P)
    (hXlaw : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hNX : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ X i ω) P)
    (hGcont : Continuous (cdf (P.map (X 0))))
    (hG0 : cdf (P.map (X 0)) 0 = 0)
    (hW : IsBrownianReal W P)
    (hWR : IndepFun (fun ω t ↦ W t ω) (fun ω t ↦ reserve N X c 0 t ω) P)
    (hPair : ∀ t, StronglyMeasurable (fun ω ↦ (reserve N X c 0 t ω, W t ω)))
    (hcbAnti : AntitoneOn cb (Set.Icc 0 1))
    (hcbCont : ContinuousOn cb (Set.Icc 0 1))
    (hcb1 : cb 1 = 0)
    (hcbSlope : ∃ L : ℝ≥0∞, 0 < L ∧
      Tendsto (fun b ↦ cb b / ENNReal.ofReal (1 - b)) (𝓝[<] 1) (𝓝 L))
    (hcbBar : ∃ bBar : ℝ, 0 < bBar ∧ ∀ b ∈ Set.Icc (0 : ℝ) 1,
      (b < bBar → ENNReal.ofReal c < cb b) ∧ (bBar ≤ b → cb b ≤ ENNReal.ofReal c))
    (hcb0 : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤ → cb 0 ≠ ⊤)
    (hf : IsHJBSolution P X rate c μ σ cb f) :
    let F := (Filtration.natural (fun t ω ↦ (reserve N X c 0 t ω, W t ω)) hPair).rightCont
    BddAbove (f '' Set.Ici 0) ∧
      (∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧ ∀ u : ℝ, 0 ≤ u →
        optimalSurvival P F N X W c μ σ u cb = ENNReal.ofReal (f u / L)) ∧
      (∀ bStar : ℝ → ℝ, (∀ x : ℝ, 0 < x → bStar x ∈ Set.Icc (0 : ℝ) 1 ∧ cb (bStar x) ≠ ⊤ ∧
          (⨆ (A : ℝ) (_ : 0 ≤ A), (hjbBracket P X rate c μ σ cb f x (bStar x) A : EReal)) =
            hjbValue P X rate c μ σ cb f x) →
        ∀ u : ℝ, 0 ≤ u → ∀ A b : ℝ≥0 → Ω → ℝ, IsStrategy P F A b →
          (∀ t ω, A t ω = optimalInvestment μ σ f
              (Function.leftLim (fun s ↦ surplus P F N X W A b c μ σ u cb s ω) t).toReal ∧
            b t ω = bStar
              (Function.leftLim (fun s ↦ surplus P F N X W A b c μ σ u cb s ω) t).toReal) →
          survivalProbability P F N X W A b c μ σ u cb =
            optimalSurvival P F N X W c μ σ u cb) ∧
      ∀ g : ℝ → ℝ, IsHJBSolution P X rate c μ σ cb g → f 0 = 1 → g 0 = 1 →
        Set.EqOn f g (Set.Ici 0)

end WantedExt.Economics.InvestmentReinsuranceRuinWanted
