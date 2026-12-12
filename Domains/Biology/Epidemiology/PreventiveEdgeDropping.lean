/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The SIR epidemic on a configuration-model network with preventive edge dropping

Individuals form a configuration-model network whose degree `D` has the law `(p_k)`, of bounded
support, mean `μ_D` and variance `σ_D²`. An infective infects each susceptible neighbour at rate
`β` along their shared edge and recovers at rate `γ`; each susceptible drops each edge to an
infective neighbour at rate `ω`, independently. Initially a vanishing fraction of the population
is infective and all others are susceptible.

## Conventions

The *large-population deterministic limit* of the epidemic is the solution of the
effective-degree system of ordinary differential equations (Eqs. (3.9)–(3.11) of the source),
`IsSolution`: `x i t` and `y i t` are the limiting fractions of susceptibles and infectives with
`i` unpaired stubs (their effective degree), and `zE t` is the limiting number of unpaired stubs
of recovered individuals, per individual. Because the degrees are bounded by `dmax`, the system
is finite: `x i` and `y i` vanish for `i > dmax`. The initial condition is that of the source,
`x i 0 = p_i - ε_i`, `y i 0 = ε_i` and `zE 0 = 0`, where the seed `ε` is a sub-profile of the
degree law (`IsSeed`). The solution is asked to be differentiable on `[0, ∞)` (with one-sided
derivatives at `0`, so in particular continuous) and to satisfy the equations at every `t ≥ 0`;
a derivative at `t` within `[t, ∞)` alone would allow jumps. The infective pressure
`ρ_E = y_E / η_E` divides by the total
number of unpaired stubs; Lean's convention `x / 0 = 0` applies where it vanishes, which does not
happen for a solution of the source's system (`η_E` stays positive).

The probability generating function and its derivative are the explicit finite sums
`f(s) = ∑ p_k s^k` and `f'(s) = ∑ k p_k s^(k-1)`, so no analytic-function API is needed.

## Main definitions

* `DegreeLaw dmax`: a degree law with support in `{0, …, dmax}` and positive mean; its `mean`
  `μ_D`, `variance` `σ_D²`, `pgf` `f_D` and `pgfDeriv` `f_D'`.
* `reproductionNumber D β γ ω`: `R₀ = β / (β + γ + ω) (μ_D + σ_D² / μ_D - 1)` (Eq. (2.1)).
* `malthusianParameter D β γ ω`: `r = β (μ_D - 2 + σ_D² / μ_D) - γ - ω` (Eq. (5.23)), the root
  of the Euler–Lotka equation `1 = (μ_D - 1 + σ_D² / μ_D) β / (r + β + γ + ω)` (Eq. (5.22)).
* `IsSeed D ε`, `seedMass`, `seedStubs`: the initially infective sub-profile, its total mass `ε`
  and its number of stubs `ε_E`.
* `IsSolution D β γ ω ε x y zE`: the effective-degree system with seed `ε`.
* `susceptibleFraction`, `infectiveFraction`, `finalSize`: `∑ x i t`, `∑ y i t` and
  `ρ = 1 - lim_{t → ∞} ∑ x i t`, the fraction ultimately infected in the deterministic epidemic.

## Main results

* `hasDerivAt_pgf`, `DegreeLaw.pgf_one`, `DegreeLaw.pgfDeriv_one`: `pgfDeriv` is the derivative of
  `pgf`, `f_D(1) = 1` and `f_D'(1) = μ_D`.
* `reproductionNumber_add_recovery`, `malthusianParameter_add_recovery`: `R₀` and `r` depend on
  `(γ, ω)` only through `γ + ω`.
* `euler_lotka_malthusianParameter`: `r` solves the Euler–Lotka equation.

## References

* F. Ball, T. Britton, K. Y. Leung and D. Sirl, *A stochastic SIR network epidemic model with
  preventive dropping of edges*, Journal of Mathematical Biology 78 (2019) 1875–1951,
  doi:10.1007/s00285-019-01329-4 (open access as PMC6469721): Section 2 (the model, Eq. (2.1)),
  Section 3 (Theorem 3.1), Section 5 (Eqs. (5.21)–(5.23), Proposition 5.1 and Remark 5.3).
-/

@[expose] public section

open Finset Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.PreventiveEdgeDropping

/-- **Probability generating function.** For coefficients `q : ℕ → ℝ` supported on
`{0, …, dmax}`, `pgf dmax q s = ∑_{k ≤ dmax} q k s^k`. With `q = p` it is `f_D`, and with
`q k = p k - ε k` it is the source's `f_{D_ε}`.

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 5.1.1, Eq. (5.3) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def pgf (dmax : ℕ) (q : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ range (dmax + 1), q k * s ^ k

/-- **Derivative of the probability generating function.** `pgfDeriv dmax q s =
∑_{k ≤ dmax} k q k s^(k-1)`, the derivative of `pgf dmax q` (`f_D'` for `q = p`).

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Proposition 5.1 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def pgfDeriv (dmax : ℕ) (q : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ k ∈ range (dmax + 1), (k : ℝ) * q k * s ^ (k - 1)

/-- `pgfDeriv dmax q` is the derivative of `pgf dmax q`. -/
theorem hasDerivAt_pgf (dmax : ℕ) (q : ℕ → ℝ) (s : ℝ) :
    HasDerivAt (pgf dmax q) (pgfDeriv dmax q s) s := by
  have h := HasDerivAt.fun_sum (u := range (dmax + 1)) (A := fun k s => q k * s ^ k)
    (A' := fun k => q k * ((k : ℝ) * s ^ (k - 1)))
    fun k _ => HasDerivAt.const_mul (q k) (hasDerivAt_pow k s)
  have e : pgfDeriv dmax q s = ∑ k ∈ range (dmax + 1), q k * ((k : ℝ) * s ^ (k - 1)) :=
    sum_congr rfl fun k _ => by ring
  rw [e]
  exact h

/-- **Degree law of bounded support.** The law `(p_k)` of the degree `D` of a typical individual:
probabilities `p k ≥ 0` that vanish for `k > dmax`, sum to `1`, and give a positive mean
`μ_D = ∑ k p_k` (the mean degree is divided by in the source's formulas).

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 2 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
structure DegreeLaw (dmax : ℕ) where
  /-- The probability `p_k = P(D = k)` of degree `k`. -/
  p : ℕ → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ k, 0 ≤ p k
  /-- The degree is at most `dmax`. -/
  eq_zero_of_lt : ∀ k, dmax < k → p k = 0
  /-- The probabilities sum to `1`. -/
  sum_eq_one : ∑ k ∈ range (dmax + 1), p k = 1
  /-- The mean degree is positive. -/
  mean_pos : 0 < ∑ k ∈ range (dmax + 1), (k : ℝ) * p k

namespace DegreeLaw

variable {dmax : ℕ}

/-- **Mean degree** `μ_D = ∑ k p_k`.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 2 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def mean (D : DegreeLaw dmax) : ℝ :=
  ∑ k ∈ range (dmax + 1), (k : ℝ) * D.p k

/-- **Degree variance** `σ_D² = ∑ (k - μ_D)² p_k`.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 2 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def variance (D : DegreeLaw dmax) : ℝ :=
  ∑ k ∈ range (dmax + 1), ((k : ℝ) - D.mean) ^ 2 * D.p k

/-- **Probability generating function** `f_D(s) = ∑ p_k s^k` of the degree law.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Proposition 5.1 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def pgf (D : DegreeLaw dmax) (s : ℝ) : ℝ :=
  Domains.Biology.Epidemiology.PreventiveEdgeDropping.pgf dmax D.p s

/-- **Derivative of the probability generating function** `f_D'(s) = ∑ k p_k s^(k-1)`.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Proposition 5.1 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def pgfDeriv (D : DegreeLaw dmax) (s : ℝ) : ℝ :=
  Domains.Biology.Epidemiology.PreventiveEdgeDropping.pgfDeriv dmax D.p s

/-- **The probability that the degree is at least two**, `P(D ≥ 2) = ∑_{k ≥ 2} p_k`. -/
noncomputable def probAtLeastTwo (D : DegreeLaw dmax) : ℝ :=
  ∑ k ∈ (range (dmax + 1)).filter (2 ≤ ·), D.p k

/-- The probability generating function of a degree law takes the value `1` at `1`. -/
theorem pgf_one (D : DegreeLaw dmax) : D.pgf 1 = 1 := by
  simpa [DegreeLaw.pgf, Domains.Biology.Epidemiology.PreventiveEdgeDropping.pgf]
    using D.sum_eq_one

/-- The derivative of the probability generating function at `1` is the mean degree. -/
theorem pgfDeriv_one (D : DegreeLaw dmax) : D.pgfDeriv 1 = D.mean := by
  simp [DegreeLaw.pgfDeriv, DegreeLaw.mean,
    Domains.Biology.Epidemiology.PreventiveEdgeDropping.pgfDeriv]

end DegreeLaw

/-- **Basic reproduction number** of the epidemic with preventive dropping,
`R₀ = β / (β + γ + ω) · (μ_D + σ_D² / μ_D - 1)`. The first factor is the probability that an
infective infects a given susceptible neighbour before it recovers or the neighbour drops the
edge; the second is the mean excess degree `E[D̃] - 1` of the size-biased neighbour degree.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Eq. (2.1) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def reproductionNumber {dmax : ℕ} (D : DegreeLaw dmax) (β γ ω : ℝ) : ℝ :=
  β / (β + γ + ω) * (D.mean + D.variance / D.mean - 1)

/-- **Malthusian growth rate** `r = β (μ_D - 2 + σ_D² / μ_D) - γ - ω` of the epidemic with
preventive dropping: where `β (μ_D - 1 + σ_D² / μ_D) ≠ 0`, the unique real root of the
Euler–Lotka equation `1 = (μ_D - 1 + σ_D² / μ_D) β / (r + β + γ + ω)`, which is Eq. (5.22) once
its integral `∫₀^∞ e^{-r t} β e^{-(β + γ + ω) t} dt = β / (r + β + γ + ω)` is evaluated
(`euler_lotka_malthusianParameter`).

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Eqs. (5.22)–(5.23) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def malthusianParameter {dmax : ℕ} (D : DegreeLaw dmax) (β γ ω : ℝ) : ℝ :=
  β * (D.mean - 2 + D.variance / D.mean) - γ - ω

/-- The basic reproduction number depends on the recovery rate `γ` and the dropping rate `ω` only
through `γ + ω`: dropping edges acts like an increased recovery rate. (Eq. (2.1) and Remark 5.3
of Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
doi:10.1007/s00285-019-01329-4.) -/
theorem reproductionNumber_add_recovery {dmax : ℕ} (D : DegreeLaw dmax) (β γ ω : ℝ) :
    reproductionNumber D β γ ω = reproductionNumber D β (γ + ω) 0 := by
  unfold reproductionNumber
  ring_nf

/-- The Malthusian growth rate depends on `γ` and `ω` only through `γ + ω`
(Remark 5.3 of Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019)
1875–1951, doi:10.1007/s00285-019-01329-4). -/
theorem malthusianParameter_add_recovery {dmax : ℕ} (D : DegreeLaw dmax) (β γ ω : ℝ) :
    malthusianParameter D β γ ω = malthusianParameter D β (γ + ω) 0 := by
  unfold malthusianParameter
  ring

/-- The Malthusian growth rate solves the Euler–Lotka equation
`1 = (μ_D - 1 + σ_D² / μ_D) β / (r + β + γ + ω)`, provided `β > 0` and the mean excess degree
`μ_D - 1 + σ_D² / μ_D` is positive (so that `β (μ_D - 1 + σ_D² / μ_D) ≠ 0`). (Eq. (5.22) of Ball,
Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
doi:10.1007/s00285-019-01329-4, with its integral evaluated.) -/
theorem euler_lotka_malthusianParameter {dmax : ℕ} (D : DegreeLaw dmax) {β γ ω : ℝ}
    (hβ : 0 < β) (hexc : 0 < D.mean - 1 + D.variance / D.mean) :
    (D.mean - 1 + D.variance / D.mean) * β /
      (malthusianParameter D β γ ω + β + γ + ω) = 1 := by
  unfold malthusianParameter
  have h : β * (D.mean - 2 + D.variance / D.mean) - γ - ω + β + γ + ω =
      (D.mean - 1 + D.variance / D.mean) * β := by ring
  rw [h]
  exact div_self (mul_pos hexc hβ).ne'

/-- **An initially infective profile (the seed).** `ε k` is the fraction of the population that
is initially infective with `k` unpaired stubs; it is nonnegative and at most the fraction `p_k`
of individuals of degree `k` (the rest of the degree class is susceptible).

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 3, before Theorem 3.1 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
structure IsSeed {dmax : ℕ} (D : DegreeLaw dmax) (ε : ℕ → ℝ) : Prop where
  /-- The seed is nonnegative. -/
  nonneg : ∀ k, 0 ≤ ε k
  /-- The seed of degree `k` is at most the degree class `p_k`. -/
  le : ∀ k, ε k ≤ D.p k

/-- **The total mass of a seed**, `ε = ∑ ε_k`: the initially infective fraction of the
population. -/
noncomputable def seedMass (dmax : ℕ) (ε : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (dmax + 1), ε k

/-- **The stubs of a seed**, `ε_E = ∑ k ε_k`: the initially infective stubs per individual.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 3, before Theorem 3.1 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def seedStubs (dmax : ℕ) (ε : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (dmax + 1), (k : ℝ) * ε k

/-- **Unpaired stubs of a profile**: `∑ i i u_i(t)`, the number of unpaired stubs per individual
attached to individuals with the effective-degree profile `u (·) t`. With `u = x` it is the
number `x_E` of stubs attached to susceptibles, with `u = y` the number `y_E` attached to
infectives. -/
noncomputable def stubs (dmax : ℕ) (u : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (dmax + 1), (i : ℝ) * u i t

/-- **The infective pressure** `ρ_E(t) = y_E(t) / η_E(t)`, where `η_E = x_E + y_E + z_E` is the
total number of unpaired stubs per individual.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Theorem 3.1, Eq. (3.12) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def infectivePressure (dmax : ℕ) (x y : ℕ → ℝ → ℝ) (zE : ℝ → ℝ) (t : ℝ) : ℝ :=
  stubs dmax y t / (stubs dmax x t + stubs dmax y t + zE t)

/-- **The large-population deterministic limit of the epidemic with preventive dropping.**
`IsSolution D β γ ω ε x y zE` says that `x i t`, `y i t` (`i = 0, 1, …`) and `zE t` solve, for
`t ≥ 0`, the effective-degree system of ordinary differential equations
`x_i' = -β ρ_E i x_i + ω ρ_E (-i x_i + (i + 1) x_{i+1})`,
`y_i' = (β + ω) (1 + ρ_E) ((i + 1) y_{i+1} - i y_i) - γ y_i + β ρ_E (i + 1) x_{i+1}`,
`z_E' = γ y_E - (β + ω) ρ_E z_E`, with `ρ_E = y_E / (x_E + y_E + z_E)`, and the initial condition
`x_i(0) = p_i - ε_i`, `y_i(0) = ε_i`, `z_E(0) = 0`. The degrees are at most `dmax`, so `x_i` and
`y_i` vanish for `i > dmax` and the system is finite.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Theorem 3.1, Eqs. (3.9)–(3.12) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
structure IsSolution {dmax : ℕ} (D : DegreeLaw dmax) (β γ ω : ℝ) (ε : ℕ → ℝ)
    (x y : ℕ → ℝ → ℝ) (zE : ℝ → ℝ) : Prop where
  /-- Initially a fraction `p_i - ε_i` of the population is susceptible with `i` stubs. -/
  x_zero : ∀ i, x i 0 = D.p i - ε i
  /-- Initially a fraction `ε_i` of the population is infective with `i` stubs. -/
  y_zero : ∀ i, y i 0 = ε i
  /-- No stub is initially attached to a recovered individual. -/
  zE_zero : zE 0 = 0
  /-- No susceptible has more than `dmax` stubs. -/
  x_eq_zero : ∀ i, dmax < i → ∀ t, 0 ≤ t → x i t = 0
  /-- No infective has more than `dmax` stubs. -/
  y_eq_zero : ∀ i, dmax < i → ∀ t, 0 ≤ t → y i t = 0
  /-- The equation for the susceptibles with `i` stubs. -/
  hasDerivWithinAt_x : ∀ i, ∀ t, 0 ≤ t → HasDerivWithinAt (x i)
    (-β * infectivePressure dmax x y zE t * i * x i t +
      ω * infectivePressure dmax x y zE t * (-(i * x i t) + (i + 1) * x (i + 1) t)) (Ici 0) t
  /-- The equation for the infectives with `i` stubs. -/
  hasDerivWithinAt_y : ∀ i, ∀ t, 0 ≤ t → HasDerivWithinAt (y i)
    ((β + ω) * (1 + infectivePressure dmax x y zE t) * ((i + 1) * y (i + 1) t - i * y i t) -
      γ * y i t + β * infectivePressure dmax x y zE t * (i + 1) * x (i + 1) t) (Ici 0) t
  /-- The equation for the stubs attached to recovered individuals. -/
  hasDerivWithinAt_zE : ∀ t, 0 ≤ t → HasDerivWithinAt zE
    (γ * stubs dmax y t - (β + ω) * infectivePressure dmax x y zE t * zE t) (Ici 0) t

/-- **The susceptible fraction** `∑ x_i(t)` of the deterministic epidemic. -/
noncomputable def susceptibleFraction (dmax : ℕ) (x : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (dmax + 1), x i t

/-- **The infective fraction** `∑ y_i(t)` of the deterministic epidemic. -/
noncomputable def infectiveFraction (dmax : ℕ) (y : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (dmax + 1), y i t

/-- **The deterministic final size** `ρ = 1 - lim_{t → ∞} ∑ x_i(t)`: the fraction of the
population ultimately infected. Where the limit does not exist this is a junk value, so
statements about it assert the existence of the limit separately.

Source: Ball, Britton, Leung and Sirl, Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 5.3 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
noncomputable def finalSize (dmax : ℕ) (x : ℕ → ℝ → ℝ) : ℝ :=
  limUnder atTop fun t => 1 - susceptibleFraction dmax x t

end Domains.Biology.Epidemiology.PreventiveEdgeDropping
