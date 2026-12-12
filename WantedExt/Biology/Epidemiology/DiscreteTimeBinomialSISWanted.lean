/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS

/-!
# Quasi-stationary distributions of the discrete-time binomial SIS model

Statements about the model of `Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS`:

* the deterministic map `F`: `isGloballyAsymptoticallyStableOn_zero_of_R₀_le_one` (`0` is globally
  asymptotically stable on `[0, 1]` if `R₀ ≤ 1`) and `exists_unique_fixedPoint_of_one_lt_R₀` (if
  `R₀ > 1`, a unique positive fixed point, globally asymptotically stable on `(0, 1]`);
* the stochastic model of population size `N`: `tendsto_survival_zero` (extinction is almost sure),
  `exists_unique_quasiStationary` and `quasiStationary_lt_one` (a unique quasi-stationary
  distribution `π^N` with eigenvalue `λ^N ∈ (0, 1)`);
* `quasiStationary_le_α`, `inv_one_sub_le_of_α_lt_one`: `λ^N ≤ α`, so the mean time to extinction
  `1 / (1 - λ^N)` is at most `1 / (1 - α)` when `α < 1`;
* `tendsto_mass_far_from_zero` (`α ≤ 1`) and `tendsto_mass_far_from_fixedPoint` (`α > 1`): `π^N`
  converges weakly to the Dirac mass at `0`, respectively at the positive fixed point `I*`;
* `exists_exponential_extinction_time`: if `α > 1`, the mean time to extinction `1 / (1 - λ^N)`
  is at least `c₁ e^{c₂ N}`.

Weak convergence of probability measures on `[0, 1]` to a Dirac mass `δ_x` is the same as
`π^N({y : |y - x| ≥ ε}) → 0` for every `ε > 0`, which is how it is stated.

Not stated here: the SIR analogue of the page. The page defines the discrete-time SIR model only
as "the corresponding model with births balancing deaths", without its equations.

## References

* S. J. Schreiber, S. Huang, J. Jiang and H. Wang, *Extinction and quasi-stationarity for
  discrete-time, endemic SIS and SIR models*, SIAM J. Appl. Math. 81 (2021), no. 5, 2195–2217,
  <https://doi.org/10.1137/20M1339015>; open copy arXiv:2005.08312v1,
  <https://doi.org/10.48550/arXiv.2005.08312>, whose numbering is used: Theorem 2.1 (the
  deterministic map), Proposition 3.1 (almost sure extinction), the paragraph after it (the
  substochastic matrix is positive, with a dominant eigenvalue in `(0, 1)` and a positive
  normalised left eigenvector, by Darroch–Seneta), Theorem 3.2 and the text after it.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DiscreteTimeBinomialSISWanted

open Real Filter Topology Set
open Domains.Biology.Epidemiology.DiscreteTimeBinomialSIS

/-- **The disease-free state is globally stable when `R₀ ≤ 1`.** For parameters in their ranges
with `R₀ ≤ 1` (equivalently `α ≤ 1`, `Params.α_le_one_iff`), the point `0` is globally
asymptotically stable on `[0, 1]` for the iterates of the map `F`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 2.1 (i), the global dynamics of the deterministic map. -/
public theorem_wanted isGloballyAsymptoticallyStableOn_zero_of_R₀_le_one (p : Params)
    (hp : p.IsValid) (hR : p.R₀ ≤ 1) : IsGloballyAsymptoticallyStableOn p.F (Icc 0 1) 0

/-- **A unique endemic fixed point, globally stable, when `R₀ > 1`.** For parameters in their ranges
with `R₀ > 1` (equivalently `α > 1`), the map `F` has a unique fixed point `I*` in `(0, 1]`, and
`I*` is globally asymptotically stable on `(0, 1]` for the iterates of `F`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 2.1 (ii), the global dynamics of the deterministic map. -/
public theorem_wanted exists_unique_fixedPoint_of_one_lt_R₀ (p : Params) (hp : p.IsValid)
    (hR : 1 < p.R₀) :
    ∃ I ∈ Ioc (0 : ℝ) 1, p.F I = I ∧ (∀ J ∈ Ioc (0 : ℝ) 1, p.F J = J → J = I) ∧
      IsGloballyAsymptoticallyStableOn p.F (Ioc 0 1) I

/-- **Extinction is almost sure.** For parameters in their ranges and every population size `N`, the
probability of being still infected after `n` steps, from any state `a + 1` of `1, …, N` infected,
tends to `0` as `n → ∞`. (The `n`th power of the substochastic matrix has row sums that are these
probabilities.)

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Proposition 3.1, almost sure extinction of the stochastic SIS model. -/
public theorem_wanted tendsto_survival_zero (p : Params) (hp : p.IsValid) (N : ℕ) (a : Fin N) :
    Tendsto (fun n : ℕ => ∑ b, (p.substochastic N ^ n) a b) atTop (𝓝 0)

/-- **A unique quasi-stationary distribution.** For parameters in their ranges and a population size
`N ≥ 1`, the substochastic matrix has exactly one quasi-stationary pair `(λ^N, π^N)`: a positive
eigenvalue with a positive left eigenvector that is a probability vector.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
the paragraph after Proposition 3.1: the matrix has positive entries (Darroch and Seneta). -/
public theorem_wanted exists_unique_quasiStationary (p : Params) (hp : p.IsValid) (N : ℕ)
    (hN : 1 ≤ N) : ∃! x : ℝ × (Fin N → ℝ), p.IsQuasiStationary N x.1 x.2

/-- **The eigenvalue of a quasi-stationary pair is less than `1`.** For parameters in their ranges
and a quasi-stationary pair `(lam, π)` of the model with population size `N`, `lam < 1`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
the paragraph after Proposition 3.1 (the dominant eigenvalue is in `(0, 1)`). -/
public theorem_wanted quasiStationary_lt_one (p : Params) (hp : p.IsValid) (N : ℕ) (lam : ℝ)
    (π : Fin N → ℝ) (h : p.IsQuasiStationary N lam π) : lam < 1

/-- **The eigenvalue is at most `α`.** For parameters in their ranges and a quasi-stationary pair
`(lam, π)` of the model with population size `N`, `lam ≤ α = β e^{-μ} + e^{-μ-γ}`. The source
states it for `α ≤ 1`; for `α > 1` it holds because `lam < 1`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 3.2 (i). -/
public theorem_wanted quasiStationary_le_α (p : Params) (hp : p.IsValid) (N : ℕ) (lam : ℝ)
    (π : Fin N → ℝ) (h : p.IsQuasiStationary N lam π) : lam ≤ p.α

/-- **The intrinsic mean time to extinction is bounded when `α < 1`.** For parameters in their
ranges with `α < 1` and a quasi-stationary pair `(lam, π)` of the model with population size `N`,
the intrinsic mean time to extinction `1 / (1 - lam)` is at most `1 / (1 - α)`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 3.2 (i). -/
public theorem_wanted inv_one_sub_le_of_α_lt_one (p : Params) (hp : p.IsValid) (hα : p.α < 1)
    (N : ℕ) (lam : ℝ) (π : Fin N → ℝ) (h : p.IsQuasiStationary N lam π) :
    1 / (1 - lam) ≤ 1 / (1 - p.α)

/-- **The quasi-stationary distributions concentrate at `0` when `α ≤ 1`.** For parameters in their
ranges with `α ≤ 1` (equivalently `R₀ ≤ 1`) and quasi-stationary pairs `(lam N, π N)` of the models
with population sizes `N ≥ 1`, for every `ε > 0` the mass that `π N` gives to the infected
fractions `(a + 1) / N ≥ ε` tends to `0` as `N → ∞`: `π N` converges weakly to the Dirac mass at
`0`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 3.2 (i). -/
public theorem_wanted tendsto_mass_far_from_zero (p : Params) (hp : p.IsValid) (hα : p.α ≤ 1)
    (lam : ℕ → ℝ) (π : (N : ℕ) → Fin N → ℝ)
    (h : ∀ N, 1 ≤ N → p.IsQuasiStationary N (lam N) (π N)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => ε ≤ ((a : ℕ) + 1 : ℝ) / N), π N a)
      atTop (𝓝 0)

/-- **The quasi-stationary distributions concentrate at the endemic fixed point when `α > 1`.** For
parameters in their ranges with `α > 1` (equivalently `R₀ > 1`), a fixed point `I*` of `F` in
`(0, 1]` and quasi-stationary pairs `(lam N, π N)` of the models with population sizes `N ≥ 1`, for
every `ε > 0` the mass that `π N` gives to the infected fractions `(a + 1) / N` with
`|(a + 1) / N - I*| ≥ ε` tends to `0` as `N → ∞`: `π N` converges weakly to the Dirac mass at `I*`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 3.2 (ii). -/
public theorem_wanted tendsto_mass_far_from_fixedPoint (p : Params) (hp : p.IsValid)
    (hα : 1 < p.α) (I : ℝ) (hI : I ∈ Ioc (0 : ℝ) 1) (hF : p.F I = I) (lam : ℕ → ℝ)
    (π : (N : ℕ) → Fin N → ℝ) (h : ∀ N, 1 ≤ N → p.IsQuasiStationary N (lam N) (π N)) (ε : ℝ)
    (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin N => ε ≤ |((a : ℕ) + 1 : ℝ) / N - I|), π N a)
      atTop (𝓝 0)

/-- **The intrinsic mean time to extinction grows exponentially when `α > 1`.** For parameters in
their ranges with `α > 1` and quasi-stationary pairs `(lam N, π N)` of the models with population
sizes `N ≥ 1`, there are `c₁, c₂ > 0` with `1 / (1 - lam N) ≥ c₁ e^{c₂ N}` for all `N ≥ 1`;
equivalently `limsup (1 / N) log (1 - lam N) < 0`.

Source: Schreiber–Huang–Jiang–Wang (SIAM J. Appl. Math. 81 (2021); numbering of arXiv:2005.08312v1),
Theorem 3.2 (ii) and the text after it. -/
public theorem_wanted exists_exponential_extinction_time (p : Params) (hp : p.IsValid)
    (hα : 1 < p.α) (lam : ℕ → ℝ) (π : (N : ℕ) → Fin N → ℝ)
    (h : ∀ N, 1 ≤ N → p.IsQuasiStationary N (lam N) (π N)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ N : ℕ, 1 ≤ N → c₁ * exp (c₂ * N) ≤ 1 / (1 - lam N)

end WantedExt.Biology.Epidemiology.DiscreteTimeBinomialSISWanted
