/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.RollingCarpetWanted

open Filter Topology

/-- Assumptions (H3)–(H5) of Almeida, Leculier and Vauchelet on a reaction term `g(f, m)` (female
density `f ∈ [0, 1]`, sterile-male density `m ≥ 0`), with `0 < α < 1`, female death rate `μ > 0` and
sterile-male death rate `μs > 0`: `g` is `C¹` on `[0, 1] × [0, ∞)`;
`g(0, 0) = g(α, 0) = g(1, 0) = 0`, the one-sided derivatives of `f ↦ g(f, 0)` satisfy
`∂_f g(0, 0) < 0`, `∂_f g(1, 0) < 0` and `∂_f g(α, 0) > 0`, `g(f, 0) < 0` for `0 < f < α`,
`g(f, 0) > 0` for `α < f < 1`, and `∫₀¹ g(f, 0) df > 0`; `∂_m g(f, m) < 0` (one-sided at `m = 0`)
for `0 < f ≤ 1` and `m ≥ 0`, and `g(f, m) → -μ f` as `m → ∞` for `f ∈ [0, 1]`; `g` is uniformly
continuous in `m`, uniformly in `f ∈ [0, 1]`; and `g(0, m) = 0` for `m ≥ 0`. The source states the
decrease in `m` for every `f`, which `g(0, m) = 0` rules out at `f = 0`; the sign conditions spell
out its term "bistable". -/
structure IsSterileMaleReaction (g : ℝ → ℝ → ℝ) (α μ μs : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  female_death_pos : 0 < μ
  sterile_death_pos : 0 < μs
  smooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2)
    (Set.Icc 0 1 ×ˢ Set.Ici 0)
  root_zero : g 0 0 = 0
  root_alpha : g α 0 = 0
  root_one : g 1 0 = 0
  stable_zero : derivWithin (fun f => g f 0) (Set.Icc 0 1) 0 < 0
  stable_one : derivWithin (fun f => g f 0) (Set.Icc 0 1) 1 < 0
  unstable_alpha : 0 < derivWithin (fun f => g f 0) (Set.Icc 0 1) α
  negative_below_alpha : ∀ f ∈ Set.Ioo 0 α, g f 0 < 0
  positive_above_alpha : ∀ f ∈ Set.Ioo α 1, 0 < g f 0
  invasion : 0 < ∫ f in (0 : ℝ)..1, g f 0
  reproduction_decreases : ∀ f ∈ Set.Ioc 0 1, ∀ m ∈ Set.Ici 0,
    derivWithin (g f) (Set.Ici 0) m < 0
  saturation : ∀ f ∈ Set.Icc 0 1, Tendsto (g f) atTop (𝓝 (-μ * f))
  uniform_in_sterile_density : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f ∈ Set.Icc 0 1, ∀ m₁ ∈ Set.Ici 0, ∀ m₂ ∈ Set.Ici 0,
      |m₁ - m₂| < δ → |g f m₁ - g f m₂| < ε
  zero_female_density : ∀ m ∈ Set.Ici 0, g 0 m = 0

/-- A solution of the moving-frame system (P₂) of Almeida, Leculier and Vauchelet with speed `c`,
carpet `(0, L)`, release rate `M` and sterile-male death rate `μs`: profiles `f` and `m` with `f` of
class `C²`, `m` of class `C¹` and `C²` off `{0, L}`, `0 ≤ f ≤ 1` and `0 ≤ m ≤ M / μs`, such that
`-c f' - f'' = g(f, m)` on `ℝ`, `-c m' - m'' = M 𝟙_(0, L) - μs m` off `x = 0` and `x = L`,
`f(-∞) = 1`, `f(+∞) = 0` and `m(±∞) = 0`. The bounds and limits of `m` follow Proposition 8; no
monotonicity of `f` is imposed. -/
def IsRollingCarpetWave (g : ℝ → ℝ → ℝ) (μs c L M : ℝ) (f m : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ContDiff ℝ 1 m ∧
    ContDiffOn ℝ 2 m ({0, L} : Set ℝ)ᶜ ∧
    (∀ x, f x ∈ Set.Icc 0 1 ∧ m x ∈ Set.Icc 0 (M / μs)) ∧
    (∀ x, -c * deriv f x - deriv (deriv f) x = g (f x) (m x)) ∧
    (∀ x, x ≠ 0 → x ≠ L →
      -c * deriv m x - deriv (deriv m) x =
        (Set.Ioo 0 L).indicator (fun _ => M) x - μs * m x) ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
    Tendsto m atBot (𝓝 0) ∧ Tendsto m atTop (𝓝 0)

/-- **Critical release rate for the rolling-carpet sterile-male strategy.** Under
(H3)–(H5), every speed `c ≤ 0` and width `L > 0` admits a finite positive critical
release rate `Π(c, L)`. For positive release rates, a solution of (P₂) exists above
that threshold and does not exist below it. For fixed `c < 0`, the threshold tends
to infinity as `L → 0⁺`, and tends to a positive `Π∞(c)` as `L → +∞`. For fixed
`L > 0`, it tends to infinity as `c → -∞`.

The smooth reaction domain, bistable sign pattern, positive death rates and positive
release rates make the source's physical assumptions explicit. The solution's
interface regularity and sterile-density bounds follow the convention of Proposition 8.
Proposition 10 and its proof define `Π∞(c)` as the large-width limit; Theorem 2 prints
an inconsistent strict inequality against that same symbol. This statement uses
Proposition 10's equality and positivity.

Source: Luis Almeida, Alexis Leculier and Nicolas Vauchelet, "Analysis of the
'Rolling carpet' strategy to eradicate an invasive species", arXiv:2106.11252 (2021),
Theorem 2 and Section 3, https://doi.org/10.48550/arXiv.2106.11252.
Published in SIAM Journal on Mathematical Analysis 55(1) (2023), 275–309,
https://doi.org/10.1137/21m1427243; the locators refer to the arXiv version. -/
public theorem_wanted exists_criticalReleaseRate {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ threshold : ℝ → ℝ → ℝ,
      (∀ c : ℝ, c ≤ 0 → ∀ L : ℝ, 0 < L → 0 < threshold c L) ∧
      (∀ c : ℝ, c ≤ 0 → ∀ L : ℝ, 0 < L → ∀ M : ℝ, 0 < M →
        (threshold c L < M → ∃ f m : ℝ → ℝ, IsRollingCarpetWave g μs c L M f m) ∧
        (M < threshold c L → ¬ ∃ f m : ℝ → ℝ, IsRollingCarpetWave g μs c L M f m)) ∧
      (∀ c : ℝ, c < 0 →
        Tendsto (threshold c) (𝓝[Set.Ioi 0] 0) atTop ∧
        ∃ limitRate : ℝ, 0 < limitRate ∧ Tendsto (threshold c) atTop (𝓝 limitRate)) ∧
      (∀ L : ℝ, 0 < L → Tendsto (fun c => threshold c L) atBot atTop)

end WantedExt.Biology.RollingCarpetWanted
