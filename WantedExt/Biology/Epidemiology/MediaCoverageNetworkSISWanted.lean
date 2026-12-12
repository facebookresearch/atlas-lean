/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MediaCoverageNetworkSIS

/-!
# Threshold of the heterogeneous mean-field SIS model with media coverage

Wang, Cao, Jin, Zhang and Sun study the model of
`Domains.Biology.Epidemiology.MediaCoverageNetworkSIS`. The statements below are:

* `attracts_box`: the box `[0, 1]^n × [m₀ / λ, (m₀ + ω N) / λ]` attracts every solution starting in
  the region `[0, 1]^n × [0, ∞)`;
* `isLocallyExponentiallyStable_E₀_of_R0_lt_one`, `isGloballyAttractingOn_E₀_of_R0_lt_one`: for
  `R₀ < 1` the disease-free equilibrium `E₀` is locally (indeed exponentially) stable and attracts
  every solution starting in the region;
* `isUnstableOn_E₀_of_one_lt_R0`: for `R₀ > 1` it is unstable;
* `R0_eq_nextGeneration`: `R₀` is the spectral radius of the next-generation matrix `F V⁻¹` at
  `E₀`, `V = μ I`.

That `E₀` is the unique disease-free equilibrium, that `R₀ = β ⟨k²⟩ / (μ ⟨k⟩)` for `m₀ = 0`
(media driven only by the prevalence does not change the threshold), and that for `m₀ > 0`
`R₀ < a β λ / (μ m₀)` for every degree distribution, with `R₀` decreasing in `m₀`, are
`Params.field_zero_iff`, `R0Formula_of_m₀_eq_zero`, `R0Formula_lt_of_pos` and
`R0Formula_strictAntiOn`, proved in the `Domains` module.

The source argues the global stability by comparison with the media-free system, asserting
`β ⟨k²⟩ / (μ ⟨k⟩) ≤ 1` from `R₀ < 1`, which does not follow when `m₀ > 0`; the statement here is
the one that the comparison with the lower bound `M ≥ m₀ / λ` of the media variable gives.

## References

* Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, *Impact of media coverage on epidemic spreading
  in complex networks*, Physica A 392 (2013) 5824–5835, doi:10.1016/j.physa.2013.07.067:
  Section 3.1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MediaCoverageNetworkSISWanted

open Domains.Biology.Epidemiology.MediaCoverageNetworkSIS MathlibExt.Analysis.ODE Filter Topology

/-- **The box attracts all solutions.** Every forward solution that starts in
`[0, 1]^n × [0, ∞)` approaches the box `[0, 1]^n × [m₀ / λ, (m₀ + ω N) / λ]`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 2
(doi:10.1016/j.physa.2013.07.067). -/
theorem_wanted attracts_box {n : ℕ} (P : Params n) {x : ℝ → (Fin n → ℝ) × ℝ}
    (hx : IsForwardSolution P.field x) (h0 : x 0 ∈ feasibleSet n) :
    Tendsto (fun t => Metric.infDist (x t) P.box) atTop (𝓝 0)

/-- **Local stability of the disease-free equilibrium** (Wang et al., Theorem 1). If `R₀ < 1`, `E₀`
is locally exponentially stable, hence locally asymptotically stable.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1, Theorem 1
(doi:10.1016/j.physa.2013.07.067). -/
theorem_wanted isLocallyExponentiallyStable_E₀_of_R0_lt_one {n : ℕ} (P : Params n)
    (h : P.R0 < 1) : IsLocallyExponentiallyStable P.field P.E₀

/-- **Global stability of the disease-free equilibrium** (Wang et al., Theorem 2). If `R₀ < 1`,
every forward solution that starts in `[0, 1]^n × [0, ∞)` converges to `E₀`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1, Theorem 2
(doi:10.1016/j.physa.2013.07.067). -/
theorem_wanted isGloballyAttractingOn_E₀_of_R0_lt_one {n : ℕ} (P : Params n) (h : P.R0 < 1) :
    IsGloballyAttractingOn P.field P.E₀ (feasibleSet n)

/-- **Instability of the disease-free equilibrium** (Wang et al., Theorem 1). If `R₀ > 1`, `E₀` is
unstable: solutions starting in `[0, 1]^n × [0, ∞)` arbitrarily close to it leave a fixed
neighbourhood of it.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1, Theorem 1
(doi:10.1016/j.physa.2013.07.067). -/
theorem_wanted isUnstableOn_E₀_of_one_lt_R0 {n : ℕ} (P : Params n) (h : 1 < P.R0) :
    IsUnstableOn P.field P.E₀ (feasibleSet n)

/-- **`R₀` is the next-generation number.** At `E₀`, with `M₀ = m₀ / λ`, the new-infection matrix
`F` and the transfer matrix `V = μ I` give `ρ(F V⁻¹) = R₀`.

Source: Y. Wang, J. Cao, Z. Jin, H. Zhang and G.-Q. Sun, "Impact of media coverage on epidemic
spreading in complex networks", Physica A 392 (2013) 5824–5835, Section 3.1
(doi:10.1016/j.physa.2013.07.067). -/
theorem_wanted R0_eq_nextGeneration {n : ℕ} (P : Params n) :
    P.R0 = MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.newInfectionMatrix
      (P.μ • (1 : Matrix (Fin n) (Fin n) ℝ))

end WantedExt.Biology.Epidemiology.MediaCoverageNetworkSISWanted
