/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix

/-!
# Linearized arrival times in a metapopulation SIR model

`N` cities are joined by a row-stochastic mobility matrix `P` with mobility rate `γ`; each city
has SIR dynamics with infection rate `α` and recovery rate `β`, `α > β`. The disease is seeded at
city `n` with infected proportion `χ₀`. The *nonlinear arrival time* `t_{mn}` at city `m` is the
first positive time at which the infected proportion `j_m` equals the threshold `κ`. Linearizing
at the disease-free state decouples the infected vector, `j(t) = χ₀ e^{(α - β - γ) t}
e^{γ P t} δ_n`, and the *linear arrival time* `τ_{mn}` is the smallest positive solution of
`κ = χ₀ e^{(α - β - γ) τ} (e^{γ P τ})_{m n}`.

This module records the results of Armbruster, Holzer, Roselli and Underwood on these arrival
times:

* the linear arrival time is smaller than the nonlinear arrival time at an arrival city, one
  whose initial infected proportion is below the threshold (their Theorem 2.1);
* keeping only the leading term of the series of `e^{γ P τ}` gives a Lambert-W estimate of the
  arrival time, with the expansion `-(d / (α - β)) log γ - (d / (α - β)) log (-log γ) + O(1)`
  as `γ → 0`, where `d` is the graph distance from the seed to city `m`: to leading order the
  effective distance is the graph distance and the effective velocity is `(α - β) / (-log γ)`;
  the network enters at order one only through the random-walk probability `ρ_m`, and a larger
  `ρ_m` gives an earlier arrival.

Source: A. Armbruster, M. Holzer, N. Roselli and L. Underwood, "Epidemic Spreading on Complex
Networks as Front Propagation into an Unstable State", Bulletin of Mathematical Biology 85
(2023), 4, https://doi.org/10.1007/s11538-022-01110-7 (preprint arXiv:2109.11985): the model
(1.1) is in Section 1; Section 2 has the linearization (2.1), the arrival times (2.2)–(2.3), the
leading-order estimate (2.4)–(2.6) and Theorem 2.1 (numbers as in the arXiv version).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MetapopulationArrivalTimeWanted

open Filter Topology Set Finset MetaMathlibExt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(s, j, r)` solves the metapopulation SIR system on the cities `V` for all times `t ≥ 0`
(with a two-sided derivative at every `t ≥ 0`): with infection rate `α`, recovery rate `β`,
mobility rate `γ` and row-stochastic mobility matrix `P`, the susceptible, infected and recovered
proportions `sₙ, jₙ, rₙ` of city `n` satisfy
`sₙ' = -α sₙ jₙ + γ ∑_{m ≠ n} Pₙₘ (sₘ - sₙ)`,
`jₙ' = α sₙ jₙ - β jₙ + γ ∑_{m ≠ n} Pₙₘ (jₘ - jₙ)` and
`rₙ' = β jₙ + γ ∑_{m ≠ n} Pₙₘ (rₘ - rₙ)`. -/
structure IsSIRSolution (α β γ : ℝ) (P : Matrix V V ℝ) (s j r : ℝ → V → ℝ) : Prop where
  /-- The susceptible proportion of each city. -/
  hasDerivAt_s : ∀ t, 0 ≤ t → ∀ n, HasDerivAt (fun u => s u n)
    (-α * s t n * j t n + γ * ∑ m ∈ univ.erase n, P n m * (s t m - s t n)) t
  /-- The infected proportion of each city. -/
  hasDerivAt_j : ∀ t, 0 ≤ t → ∀ n, HasDerivAt (fun u => j u n)
    (α * s t n * j t n - β * j t n + γ * ∑ m ∈ univ.erase n, P n m * (j t m - j t n)) t
  /-- The recovered proportion of each city. -/
  hasDerivAt_r : ∀ t, 0 ≤ t → ∀ n, HasDerivAt (fun u => r u n)
    (β * j t n + γ * ∑ m ∈ univ.erase n, P n m * (r t m - r t n)) t

/-- The disease is seeded in city `n` with infected proportion `χ₀`: `sₙ(0) = 1 - χ₀`,
`jₙ(0) = χ₀`, `rₙ(0) = 0`, and every other city is disease free, `sₗ(0) = 1`,
`jₗ(0) = rₗ(0) = 0`. -/
def IsSeededAt (n : V) (χ₀ : ℝ) (s j r : ℝ → V → ℝ) : Prop :=
  s 0 n = 1 - χ₀ ∧ j 0 n = χ₀ ∧ r 0 n = 0 ∧ ∀ l, l ≠ n → s 0 l = 1 ∧ j 0 l = 0 ∧ r 0 l = 0

/-- The infected proportion of city `m` in the system linearized at the disease-free state, from
a seed of size `χ₀` in city `n`: `χ₀ e^{(α - β - γ) τ} (e^{γ P τ})_{m n}`, the `m`-th component
of `χ₀ e^{(α - β - γ) τ} e^{γ P τ} δ_n`. -/
noncomputable def linearInfected (α β γ : ℝ) (P : Matrix V V ℝ) (n m : V) (χ₀ τ : ℝ) : ℝ :=
  χ₀ * Real.exp ((α - β - γ) * τ) * (NormedSpace.exp ((γ * τ) • P)) m n

/-- The positive times at which the linearized infected proportion of city `m` equals the
threshold `κ`; its least element is the linear arrival time `τ_{mn}`. -/
def linearArrivalTimes (α β γ : ℝ) (P : Matrix V V ℝ) (n m : V) (χ₀ κ : ℝ) : Set ℝ :=
  {τ | 0 < τ ∧ κ = linearInfected α β γ P n m χ₀ τ}

/-- The positive times at which the infected proportion `j` of city `m` equals the threshold
`κ`; its least element is the nonlinear arrival time `t_{mn}`. -/
def nonlinearArrivalTimes (j : ℝ → V → ℝ) (m : V) (κ : ℝ) : Set ℝ :=
  {t | 0 < t ∧ j t m = κ}

/-- **The linear arrival time is a lower bound for the nonlinear arrival time** (Armbruster–
Holzer–Roselli–Underwood, Theorem 2.1). Let `P` be a row-stochastic matrix on the cities `V`
(`P ∈ Matrix.rowStochastic ℝ V`), `0 < β < α` and `γ > 0`, and let `(s, j, r)` be a solution of
the metapopulation SIR system, seeded at city `n` with infected proportion `0 < χ₀ < 1`. Let
`κ > 0` be an arrival threshold for city `m` that the initial infected proportion of `m` is below
(`m ≠ n`, or `χ₀ < κ`). If the
nonlinear arrival time at `m` exists, the first positive time `t` with `j_m(t) = κ`, then the
linear arrival time `τ` also exists, the smallest positive solution of
`κ = χ₀ e^{(α - β - γ) τ} (e^{γ P τ})_{m n}`, and `τ < t`. No smallness of `γ` is needed.
The source defines the arrival time as the first time the infected proportion of `m` exceeds the
threshold, which presupposes that it starts below it, but its Theorem 2.1 does not write that
hypothesis. It is necessary: with one city (`V` a single point, `P = 1`), `α = 2`, `β = 1`,
`χ₀ = 1/2` and `κ = 3/10`, `m = n`, the infected proportion decreases from `1/2` to `0`, so
the first positive time with `j_m = κ` exists, while the linearized infected proportion
`χ₀ e^{(α - β) τ} ≥ χ₀ > κ` never equals `κ`, so no linear arrival time exists. -/
theorem_wanted linearArrivalTime_lt_nonlinearArrivalTime {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α β γ : ℝ} (hβ : 0 < β) (hαβ : β < α) (hγ : 0 < γ)
    {s j r : ℝ → V → ℝ} (hsol : IsSIRSolution α β γ P s j r) {n m : V} {χ₀ κ : ℝ}
    (hχ₀ : χ₀ ∈ Ioo (0 : ℝ) 1) (hinit : IsSeededAt n χ₀ s j r) (hκ : 0 < κ)
    (hm : m ≠ n ∨ χ₀ < κ) {t : ℝ} (ht : IsLeast (nonlinearArrivalTimes j m κ) t) :
    ∃ τ, IsLeast (linearArrivalTimes α β γ P n m χ₀ κ) τ ∧ τ < t

/-- The graph distance `d_m` between the seed city `n` and city `m`: the least `k` such that the
random walk with transition matrix `P` started at `m` is at `n` after exactly `k` steps with
positive probability, `(P ^ k) m n > 0` (infection reaches `m` from `n` against the direction of
the walk, since `jₘ'` receives `γ Pₘₗ jₗ`). It is `0` when there is no such `k`. -/
noncomputable def graphDistance (P : Matrix V V ℝ) (n m : V) : ℕ :=
  sInf {k : ℕ | 0 < (P ^ k) m n}

/-- The random-walk probability `ρ_m = δ_mᵀ P^{d_m} δ_n` that the walk with transition matrix `P`
joins city `m` to the seed `n` in exactly `d_m = graphDistance P n m` steps. -/
noncomputable def walkProbability (P : Matrix V V ℝ) (n m : V) : ℝ :=
  (P ^ graphDistance P n m) m n

/-- The leading-order Lambert-W estimate of the arrival time in a city at graph distance `d`,
`τ = d / (α - β) · W ((1 / γ) ((α - β) / d) (d! κ / (ρ χ₀))^{1 / d})`, where `W` is the principal
real branch of the Lambert W function and `ρ` the random-walk probability. -/
noncomputable def leadingOrderArrivalTime (α β γ κ χ₀ ρ : ℝ) (d : ℕ) : ℝ :=
  (d / (α - β)) * lambertW ((1 / γ) * ((α - β) / d) *
    ((d.factorial * κ) / (ρ * χ₀)) ^ ((1 : ℝ) / d))

/-- The three-term expansion of the leading-order arrival time as `γ → 0`:
`-(d / (α - β)) log γ - (d / (α - β)) log (-log γ)
  - (d / (α - β)) log ((d / (α - β)) (ρ χ₀ / (d! κ))^{1 / d})`. -/
noncomputable def arrivalTimeExpansion (α β γ κ χ₀ ρ : ℝ) (d : ℕ) : ℝ :=
  -(d / (α - β)) * Real.log γ - (d / (α - β)) * Real.log (-Real.log γ)
    - (d / (α - β)) * Real.log ((d / (α - β)) * ((ρ * χ₀) / (d.factorial * κ)) ^ ((1 : ℝ) / d))

/-- **Small-mobility expansion of the leading-order arrival time** (Armbruster–Holzer–Roselli–
Underwood, (2.5)–(2.6)). Let `β < α`, `κ, χ₀, ρ > 0` and `d ≥ 1`. As the mobility rate
`γ → 0⁺`, the Lambert-W estimate `leadingOrderArrivalTime α β γ κ χ₀ ρ d` equals
`-(d / (α - β)) log γ - (d / (α - β)) log (-log γ)
  - (d / (α - β)) log ((d / (α - β)) (ρ χ₀ / (d! κ))^{1 / d})` up to an error that tends to
`0`. -/
theorem_wanted leadingOrderArrivalTime_expansion {α β κ χ₀ ρ : ℝ} (hαβ : β < α)
    (hκ : 0 < κ) (hχ₀ : 0 < χ₀) (hρ : 0 < ρ) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun γ => leadingOrderArrivalTime α β γ κ χ₀ ρ d - arrivalTimeExpansion α β γ κ χ₀ ρ d)
      (𝓝[>] 0) (𝓝 0)

/-- **A larger random-walk probability gives an earlier arrival** (Armbruster–Holzer–Roselli–
Underwood, remark after (2.6), where "larger values of the random walk probability `ρ_m` lead to
faster arrival times" for the order-one term of the expansion). Here it is stated for the
Lambert-W estimate (2.5) itself: for `β < α`, `γ, κ, χ₀ > 0` and `d ≥ 1`, the leading-order
arrival time is strictly decreasing in the random-walk probability `ρ` on `(0, ∞)`. -/
theorem_wanted leadingOrderArrivalTime_strictAntiOn {α β γ κ χ₀ : ℝ} (hαβ : β < α) (hγ : 0 < γ)
    (hκ : 0 < κ) (hχ₀ : 0 < χ₀) {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (fun ρ => leadingOrderArrivalTime α β γ κ χ₀ ρ d) (Ioi 0)

/-- **The linear arrival time is the leading-order estimate as `γ → 0`.** Let `P` be a
row-stochastic matrix, `β < α`, `κ > 0`, `0 < χ₀ < 1`, and let `m ≠ n` be cities such that
some walk with positive probability joins `m` to `n`. Put `d = graphDistance P n m` and
`ρ = walkProbability P n m`. Then for all small enough mobility rates `γ > 0` the linear arrival
time `τ(γ)`, the least positive solution of `κ = χ₀ e^{(α - β - γ) τ} (e^{γ P τ})_{m n}`, exists,
and `τ(γ) - leadingOrderArrivalTime α β γ κ χ₀ ρ d → 0` as `γ → 0⁺`. This is the content of the
source's assumption that the leading term of the series of `e^{γ P τ}` dominates for small `γ`.
The source does not prove this asymptotic equivalence: it states the Lambert-W estimate (2.5) as
the solution of its leading-order equation (2.4), whose exponent carries `α - β - γ` while (2.5)
carries `α - β`, and refers for the expansion to L. M. Chen, M. Holzer and A. Shapiro, Chaos 28
(2018) 013105, https://doi.org/10.1063/1.5002009. -/
theorem_wanted linearArrivalTime_sub_leadingOrder_tendsto {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α β κ χ₀ : ℝ} (hαβ : β < α) (hκ : 0 < κ)
    (hχ₀ : χ₀ ∈ Ioo (0 : ℝ) 1) {n m : V} (hmn : m ≠ n) (hwalk : ∃ k, 0 < (P ^ k) m n) :
    ∃ τ : ℝ → ℝ,
      (∀ᶠ γ in 𝓝[>] (0 : ℝ), IsLeast (linearArrivalTimes α β γ P n m χ₀ κ) (τ γ)) ∧
      Tendsto (fun γ => τ γ - leadingOrderArrivalTime α β γ κ χ₀ (walkProbability P n m)
        (graphDistance P n m)) (𝓝[>] 0) (𝓝 0)

end WantedExt.Biology.Epidemiology.MetapopulationArrivalTimeWanted
