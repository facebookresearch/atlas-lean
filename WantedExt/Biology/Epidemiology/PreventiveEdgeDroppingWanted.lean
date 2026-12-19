/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PreventiveEdgeDropping

/-!
# Reproduction number and final size under preventive edge dropping

Ball, Britton, Leung and Sirl study the Markovian SIR epidemic on a configuration-model network
of bounded degrees in which susceptibles also drop each edge to an infective neighbour at rate
`ω` (`Domains.Biology.Epidemiology.PreventiveEdgeDropping`). The statements below are:

* `reproductionNumber_strictAntiOn_dropRate`, `reproductionNumber_eq_zero`: `R₀` of Eq. (2.1)
  is strictly decreasing in `ω` when `β > 0` and `P(D ≥ 2) > 0`, and is `0` for every `ω`
  otherwise;
* `exists_unique_isSolution`: the large-population deterministic limit (the effective-degree
  system of Theorem 3.1) has a unique solution for each seed with `ε_E > 0` (Remark 3.3; it
  makes the statements below non-vacuous);
* `finalSize_tendsto_of_one_lt_reproductionNumber`: for `R₀ > 1` the fixed-point equation of
  Proposition 5.1 has a unique root `s` in `[0, 1)`, and the deterministic final size of the
  epidemic started by a vanishing infective fraction tends to `1 - f_D(s)`;
* `susceptibleFraction_eq_increasedRecovery`, `infectiveFraction_lt_increasedRecovery`:
  Remark 5.3. The susceptible fraction of the limit depends on `(γ, ω)` only through `γ + ω`,
  as do `R₀`, the Malthusian growth rate and the final size, but the infectives do not.

The source's remark states the first claim for the limit `x(t)` of the susceptibles classified by
their effective degree. That vector does not coincide with the one of the epidemic without
dropping, whose degree-`0` component is constant, while here dropped edges raise it (the equation
for `x_0` has the term `ω ρ_E x_1`). The statement here is for the susceptible fraction
`∑ x_i`, which does coincide (`x(t) = f_{D_ε}(θ(t))` for the common solution `θ` of Eq. (5.21)).
The source's remark that the central-limit fluctuations differ is not stated.

## References

* F. Ball, T. Britton, K. Y. Leung and D. Sirl, *A stochastic SIR network epidemic model with
  preventive dropping of edges*, Journal of Mathematical Biology 78 (2019) 1875–1951,
  doi:10.1007/s00285-019-01329-4 (open access as PMC6469721): Eq. (2.1), Theorem 3.1,
  Remark 3.3, Eqs. (5.21)–(5.23), Proposition 5.1 and Remarks 5.2–5.3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PreventiveEdgeDroppingWanted

open Domains.Biology.Epidemiology.PreventiveEdgeDropping
open Filter Set
open scoped Topology

/-- **`R₀` decreases with the dropping rate.** If `β > 0` and `P(D ≥ 2) > 0`, the basic
reproduction number `R₀ = β / (β + γ + ω) (μ_D + σ_D² / μ_D - 1)` is strictly decreasing in the
dropping rate `ω ∈ [0, ∞)`. The source states only that `R₀` is a monotonically decreasing
function of `ω`; the strictness under these hypotheses is not proved there, it follows from
Eq. (2.1).

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 2, Eq. (2.1) and the remarks after it (doi:10.1007/s00285-019-01329-4, open access as
PMC6469721); the mean excess degree is `E[D(D - 1)] / μ_D`, which is positive exactly when
`P(D ≥ 2) > 0`. -/
theorem_wanted reproductionNumber_strictAntiOn_dropRate {dmax : ℕ} (D : DegreeLaw dmax)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hD : 0 < D.probAtLeastTwo) :
    StrictAntiOn (fun ω => reproductionNumber D β γ ω) (Ici 0)

/-- **`R₀` vanishes otherwise.** If `β = 0` or `P(D ≥ 2) = 0`, then `R₀ = 0` for every
dropping rate `ω`: either `β = 0`, or the mean excess degree `E[D(D - 1)] / μ_D` vanishes. The
source does not prove this; it follows from Eq. (2.1).

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Section 2, Eq. (2.1) (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
theorem_wanted reproductionNumber_eq_zero {dmax : ℕ} (D : DegreeLaw dmax) {β γ : ℝ}
    (h : β = 0 ∨ D.probAtLeastTwo = 0) : ∀ ω : ℝ, reproductionNumber D β γ ω = 0

/-- **The deterministic limit is well posed.** For rates `β ≥ 0`, `γ ≥ 0`, `ω ≥ 0` and a seed
`ε` of the degree law with `ε_E > 0`, the effective-degree system `IsSolution` has a solution on
`[0, ∞)`, and any two solutions agree on `[0, ∞)`.

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Theorem 3.1 and Remark 3.3, where existence and uniqueness follow from standard results for
the finite system (doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
theorem_wanted exists_unique_isSolution {dmax : ℕ} (D : DegreeLaw dmax) {β γ ω : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hω : 0 ≤ ω) {ε : ℕ → ℝ} (hε : IsSeed D ε)
    (hstubs : 0 < seedStubs dmax ε) :
    ∃ (x y : ℕ → ℝ → ℝ) (zE : ℝ → ℝ), IsSolution D β γ ω ε x y zE ∧
      ∀ (x' y' : ℕ → ℝ → ℝ) (zE' : ℝ → ℝ), IsSolution D β γ ω ε x' y' zE' →
        (∀ i, ∀ t, 0 ≤ t → x' i t = x i t ∧ y' i t = y i t) ∧ ∀ t, 0 ≤ t → zE' t = zE t

/-- **Reproduction number and final size under preventive edge dropping** (Proposition 5.1(b)).
Let `D` be a degree law of bounded support, `β > 0`, `γ ≥ 0`, `ω ≥ 0`, and suppose
`R₀ > 1`. Then the equation `(β + ω + γ) s - (ω + γ) = (β / μ_D) f_D'(s)` has exactly one
solution `s` in `[0, 1)`, and, for every sequence of seeds `ε⁽ⁿ⁾` of the degree law with positive
infective stubs whose total mass tends to `0` (the epidemic started by a vanishing infective
fraction), and every sequence of solutions `(x⁽ⁿ⁾, y⁽ⁿ⁾, z_E⁽ⁿ⁾)` of the effective-degree system
(`IsSolution`, the large-population deterministic limit) from these seeds, the susceptible
fraction `∑ x_i(t)` of each converges as `t → ∞`, and the deterministic final sizes
`ρ⁽ⁿ⁾ = 1 - lim_t ∑ x_i(t)`, the fractions ultimately infected, tend to `ρ = 1 - f_D(s)`. The
statement asks the total seed mass `∑ ε_i` to tend to `0`, which is stronger than the source's
`ε_E ↓ 0` and necessary: seeds of degree `0` do not count in `ε_E` but are infected from the start,
so they would shift the limit.

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Proposition 5.1 (b) and its proof, with Theorem 3.1 for the system
(doi:10.1007/s00285-019-01329-4, open access as PMC6469721). -/
theorem_wanted finalSize_tendsto_of_one_lt_reproductionNumber {dmax : ℕ} (D : DegreeLaw dmax)
    {β γ ω : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hω : 0 ≤ ω)
    (hR : 1 < reproductionNumber D β γ ω) :
    ∃ s : ℝ, s ∈ Ico (0 : ℝ) 1 ∧
      (β + ω + γ) * s - (ω + γ) = β / D.mean * D.pgfDeriv s ∧
      (∀ s' : ℝ, s' ∈ Ico (0 : ℝ) 1 →
        (β + ω + γ) * s' - (ω + γ) = β / D.mean * D.pgfDeriv s' → s' = s) ∧
      ∀ (ε : ℕ → ℕ → ℝ) (x y : ℕ → ℕ → ℝ → ℝ) (zE : ℕ → ℝ → ℝ),
        (∀ n, IsSeed D (ε n)) → (∀ n, 0 < seedStubs dmax (ε n)) →
        Tendsto (fun n => seedMass dmax (ε n)) atTop (𝓝 0) →
        (∀ n, IsSolution D β γ ω (ε n) (x n) (y n) (zE n)) →
        (∀ n, ∃ r : ℝ, Tendsto (fun t => 1 - susceptibleFraction dmax (x n) t) atTop (𝓝 r)) ∧
          Tendsto (fun n => finalSize dmax (x n)) atTop (𝓝 (1 - D.pgf s))

/-- **Dropping edges acts as an increased recovery rate on the susceptibles** (Remark 5.3). For
rates `β > 0`, `γ ≥ 0`, `ω ≥ 0` and a seed `ε` with `ε_E > 0`, the susceptible fraction `∑ x_i(t)`
of the deterministic epidemic with recovery rate `γ` and dropping rate `ω` equals that of the
epidemic without dropping (`ω = 0`) and with recovery rate `γ + ω`, from the same seed, for all
`t ≥ 0`. In particular their deterministic final sizes `ρ` coincide, as do `R₀` and the
Malthusian growth rate (`reproductionNumber_add_recovery`,
`malthusianParameter_add_recovery`).

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Remark 5.3 and Eqs. (5.12), (5.16), (5.18)–(5.21) (doi:10.1007/s00285-019-01329-4, open access as
PMC6469721): `∑ x_i(t) = f_{D_ε}(θ(t))` where `θ` solves Eq. (5.21), whose coefficients involve
`γ` and `ω` only through `γ + ω`. The source words the claim for the limit `x(t)` of the
susceptibles classified by effective degree; the statement here is for their total, which is what
the equations imply (see the module documentation). -/
theorem_wanted susceptibleFraction_eq_increasedRecovery {dmax : ℕ} (D : DegreeLaw dmax)
    {β γ ω : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hω : 0 ≤ ω) {ε : ℕ → ℝ} (hε : IsSeed D ε)
    (hstubs : 0 < seedStubs dmax ε) {x y x' y' : ℕ → ℝ → ℝ} {zE zE' : ℝ → ℝ}
    (h : IsSolution D β γ ω ε x y zE) (h' : IsSolution D β (γ + ω) 0 ε x' y' zE') :
    ∀ t : ℝ, 0 ≤ t → susceptibleFraction dmax x t = susceptibleFraction dmax x' t

/-- **The infectives do differ** (Remark 5.3). If `ω > 0` and a positive fraction of the population
is initially infective, then at every time `t > 0` there are strictly more infectives in the limit
of the epidemic with recovery rate `γ` and dropping rate `ω` than in the limit of the epidemic
without dropping and with recovery rate `γ + ω`, started from the same seed, because infectives
recover more quickly in the second model. In particular the limiting infective profiles
`(y_i(t))` differ.

Source: F. Ball, T. Britton, K. Y. Leung and D. Sirl, "A stochastic SIR network epidemic model
with preventive dropping of edges", Journal of Mathematical Biology 78 (2019) 1875–1951,
Remark 5.3 (doi:10.1007/s00285-019-01329-4, open access as PMC6469721), which states that the
infectives differ and that at any time `t > 0` there are more infectives with dropping. -/
theorem_wanted infectiveFraction_lt_increasedRecovery {dmax : ℕ} (D : DegreeLaw dmax)
    {β γ ω : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) (hω : 0 < ω) {ε : ℕ → ℝ} (hε : IsSeed D ε)
    (hmass : 0 < seedMass dmax ε) {x y x' y' : ℕ → ℝ → ℝ} {zE zE' : ℝ → ℝ}
    (h : IsSolution D β γ ω ε x y zE) (h' : IsSolution D β (γ + ω) 0 ε x' y' zE') :
    ∀ t : ℝ, 0 < t → infectiveFraction dmax y' t < infectiveFraction dmax y t

end WantedExt.Biology.Epidemiology.PreventiveEdgeDroppingWanted
