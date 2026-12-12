/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The rolling-carpet killing strategy for a bistable population

Almeida, Leculier and Vauchelet study a population density `u ∈ [0, 1]` on the
line obeying `∂ₜu - ∂ₓₓu = g(u)` with a bistable growth term `g` whose
integral over `[0, 1]` is positive, so that the natural travelling wave
invades the empty state, and an intervention that kills at rate `μ` on an
interval of length `L` moving at speed `c ≤ 0`, against the invasion. In the
moving frame this is the travelling wave problem

`-c u' - u'' = g(u) 1_{x < 0 ∪ x > L} - μ 1_{0 < x < L} u`, `u(-∞) = 1`,
`u(+∞) = 0`.

Their Theorem 1 gives a threshold length: a decreasing bijection `Λ` from
`(-∞, 0]` onto `[Λ₀, ∞)` such that the problem has no solution below it — the
population closing up behind the carpet — and a decreasing solution above it,
a wave pushing the population back at speed `|c|`; at the threshold itself the
answer depends on whether `|c|` exceeds `2 √(g'(α))`.

`IsBistable` carries the hypotheses on `g`, with the derivative values at the
three zeros as fields, and `IsSolutionP1` is the problem above: `u` is
differentiable, its derivative is differentiable off the two interfaces, the
equation holds off them, and `u` tends to `1` at `-∞` and to `0` at `+∞`. The
statements are the page's, including the monotonicity of the solutions in `L`
and the behaviour at the threshold under convexity of `g` on `(0, α)`.

Sources: Luis Almeida, Alexis Leculier and Nicolas Vauchelet, "Analysis of the
'rolling carpet' strategy to eradicate an invasive species", SIAM Journal on
Mathematical Analysis 55(1) (2023), 275-309,
https://doi.org/10.1137/21M1427243; read in arXiv:2106.11252, whose numbering
the page uses: Theorem 1 and Section 2 (Propositions 1 to 3),
https://doi.org/10.48550/arXiv.2106.11252.
-/

namespace WantedExt.Biology.PopulationDynamics.RollingCarpetWanted

open Filter Topology

/-- The bistable growth term of the page: zeros at `0`, `α` and `1`, stable at
`0` and `1`, unstable at `α`, with positive integral over `[0, 1]`. The
derivatives at the three zeros are carried as fields. -/
structure IsBistable (g : ℝ → ℝ) (α g₀' gα' g₁' : ℝ) : Prop where
  α_mem : α ∈ Set.Ioo (0 : ℝ) 1
  zero_zero : g 0 = 0
  zero_α : g α = 0
  zero_one : g 1 = 0
  deriv_zero : HasDerivAt g g₀' 0
  deriv_α : HasDerivAt g gα' α
  deriv_one : HasDerivAt g g₁' 1
  deriv_zero_neg : g₀' < 0
  deriv_α_pos : 0 < gα'
  deriv_one_neg : g₁' < 0
  integral_pos : 0 < ∫ u in (0 : ℝ)..1, g u

/-- The value `β ∈ (α, 1)` of the page, where the integral of `g` from `0`
vanishes. -/
def IsBalancePoint (g : ℝ → ℝ) (α β : ℝ) : Prop :=
  β ∈ Set.Ioo α 1 ∧ ∫ u in (0 : ℝ)..β, g u = 0

/-- The travelling wave problem `(P₁)` in the frame of the killing interval:
off the two interfaces `u` solves `-c u' - u'' = g(u)` outside `[0, L]` and
`-c u' - u'' = -μ u` inside it, `u` and its derivative are continuous, and `u`
runs from `1` at `-∞` to `0` at `+∞`. -/
structure IsSolutionP1 (g : ℝ → ℝ) (μ c L : ℝ) (u u' : ℝ → ℝ) : Prop where
  hasDeriv : ∀ x, HasDerivAt u (u' x) x
  hasDeriv₂ : ∀ x ∉ ({0, L} : Set ℝ), ∃ v, HasDerivAt u' v x ∧
    -c * u' x - v = (if x < 0 ∨ L < x then g (u x) else -μ * u x)
  mem_Icc : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1
  tendsto_atBot : Tendsto u atBot (𝓝 1)
  tendsto_atTop : Tendsto u atTop (𝓝 0)

/-- **The threshold length of the rolling carpet** (Almeida, Leculier and
Vauchelet, Theorem 1). For a bistable `g`, a killing rate `μ` with
`-μ u ≤ g u` on `[0, 1]`, there are a positive `Λ₀` and a decreasing
bijection `Λ` from the speeds `(-∞, 0]` onto the lengths `[Λ₀, ∞)` such that,
for every speed `c ≤ 0`: below the threshold the problem has no solution, and
every solution of the equation that equals `1` at `-∞` equals `1` at `+∞`, so
the population closes up behind the carpet; above it there is a decreasing
solution, a wave pushing the population back at speed `|c|`; and solutions for
larger lengths lie below those for smaller ones.

Source: L. Almeida, A. Leculier and N. Vauchelet, "Analysis of the 'rolling
carpet' strategy to eradicate an invasive species", SIAM J. Math. Anal. 55(1)
(2023), 275-309, Theorem 1 (arXiv:2106.11252). -/
theorem_wanted exists_threshold (g : ℝ → ℝ) (α g₀' gα' g₁' μ : ℝ)
    (hg : IsBistable g α g₀' gα' g₁') (hμ : 0 < μ)
    (hμg : ∀ u ∈ Set.Icc (0 : ℝ) 1, -μ * u ≤ g u) :
    ∃ Λ₀ > 0, ∃ Λ : ℝ → ℝ,
      (StrictAntiOn Λ (Set.Iic 0) ∧ Set.BijOn Λ (Set.Iic 0) (Set.Ici Λ₀)) ∧
      (∀ c ≤ (0 : ℝ), ∀ L < Λ c, ¬ ∃ u u', IsSolutionP1 g μ c L u u') ∧
      (∀ c ≤ (0 : ℝ), ∀ L > Λ c, ∃ u u', IsSolutionP1 g μ c L u u' ∧
        StrictAnti u) ∧
      ∀ c ≤ (0 : ℝ), ∀ L₁ L₂, Λ c < L₁ → L₁ < L₂ →
        ∀ u₁ u₁' u₂ u₂', IsSolutionP1 g μ c L₁ u₁ u₁' →
          IsSolutionP1 g μ c L₂ u₂ u₂' → ∀ x, u₂ x ≤ u₁ x

/-- **At the threshold** (Almeida, Leculier and Vauchelet, Theorem 1). When
`g` is convex on `(0, α)`, the threshold length itself carries a solution
exactly for the slow carpets: for `-2 √(g'(α)) < c ≤ 0` there is one, and it
leaves the killing interval flat at a value between `α` and the balance point
`β`; for `c ≤ -2 √(g'(α))` there is none, and the exit values of the
solutions just above the threshold tend to `α`.

Source: L. Almeida, A. Leculier and N. Vauchelet, "Analysis of the 'rolling
carpet' strategy to eradicate an invasive species", SIAM J. Math. Anal. 55(1)
(2023), 275-309, Theorem 1 (arXiv:2106.11252). -/
theorem_wanted threshold_behaviour (g : ℝ → ℝ) (α β g₀' gα' g₁' μ : ℝ)
    (hg : IsBistable g α g₀' gα' g₁') (hβ : IsBalancePoint g α β) (hμ : 0 < μ)
    (hμg : ∀ u ∈ Set.Icc (0 : ℝ) 1, -μ * u ≤ g u)
    (hconv : ConvexOn ℝ (Set.Ioo 0 α) g) (Λ₀ : ℝ) (Λ : ℝ → ℝ)
    (hΛ : (StrictAntiOn Λ (Set.Iic 0) ∧ Set.BijOn Λ (Set.Iic 0) (Set.Ici Λ₀)) ∧
      (∀ c ≤ (0 : ℝ), ∀ L < Λ c, ¬ ∃ u u', IsSolutionP1 g μ c L u u') ∧
      ∀ c ≤ (0 : ℝ), ∀ L > Λ c, ∃ u u', IsSolutionP1 g μ c L u u' ∧
        StrictAnti u) :
    (∀ c, -2 * Real.sqrt gα' < c → c ≤ 0 →
        ∃ u u', IsSolutionP1 g μ c (Λ c) u u' ∧ u' (Λ c) = 0 ∧
          α < u (Λ c) ∧ u (Λ c) ≤ β) ∧
      ∀ c ≤ -2 * Real.sqrt gα',
        (¬ ∃ u u', IsSolutionP1 g μ c (Λ c) u u') ∧
          ∀ ε > 0, (∀ L > Λ c, ∀ u u', IsSolutionP1 g μ c L u u' →
              u L < α + ε) ∧
            ∃ L > Λ c, ∃ u u', IsSolutionP1 g μ c L u u' ∧ α - ε < u L

end WantedExt.Biology.PopulationDynamics.RollingCarpetWanted
