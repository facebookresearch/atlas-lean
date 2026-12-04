/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential

/-!
# Almost-sure limits of the site frequency spectrum of an exponentially growing population

Gunnarsson, Leder and Zhang's limit theorems for the continuous-time Galton–Watson process with
neutral mutations of `Domains.Biology.CancerGenomics.ExponentialPopulationSFS`: individuals live
`Exp(a)` times (`a > 0`) and leave `k` offspring with probability `u_k`, the offspring mean
`m = ∑_k k u_k` exceeds `1`, the third moment `∑_k k³ u_k` is finite, mutations arise at rate
`ν > 0` per individual, and `λ = a (m - 1)`. Almost surely on the survival event `Ω_∞`:

* `e^{-λ t} Z(t)` converges to `Y`, `e^{-λ t} S_j(t) → ν Y ∫_0^∞ e^{-λ s} p_j(s) ds` and
  `S_j(τ_N) / N → ν ∫_0^∞ e^{-λ s} p_j(s) ds` for every `j ≥ 1`, and the same holds for `M` with
  `p_j(s)` replaced by `1 - p_0(s)` (`sfs_limits`);
* `τ_N - λ⁻¹ ln(N / Y) → 0` (`hittingTime_sub_log_tendsto`);
* in the birth–death case `u_0 + u_2 = 1`, `u_2 > u_0`, the extinction probability is
  `p = u_0 / u_2`, `Y` given `Ω_∞` is exponential with mean `1 / q` (`q = 1 - p`), and the limits
  take the explicit forms of `bdSfsConstant` and `bdBurdenConstant` (`birthDeath_limits`).

The analytic parts of the birth–death case, the constants `∫_0^∞ e^{-λ s} p_j(s) ds` for
Kendall's law in closed form, and the singleton proportion and the estimators of Section 5, are
proved in `Domains.Biology.CancerGenomics.ExponentialPopulationSFS`.

## References

* E. B. Gunnarsson, K. Leder and X. Zhang, *Limit theorems for the site frequency spectrum of
  neutral mutations in an exponentially growing population*, Stochastic Processes and their
  Applications 182 (2025), 104565, <https://doi.org/10.1016/j.spa.2025.104565>;
  arXiv:2307.03346: Section 2, Theorem 1, Propositions 1–2 and Corollary 1.
-/

@[expose] public section

open Real Filter Topology MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

/-- **Almost-sure limits of the site frequency spectrum at a fixed time and at a fixed size.**
Let `a > 0` be the rate of the exponential lifetimes, `ν > 0` the mutation rate and `u` an
offspring law with mean `m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k`
summable), and let `λ = growthRate a u = a (m - 1)`. Then for `noiseLaw u`-almost every `ω`
that survives (`Survives a ω`):

1. `e^{-λ t} Z(t)` converges to `Y = martingaleLimit a u ω` as `t → ∞`;
2. for every `j ≥ 1`, `e^{-λ t} S_j(t) → ν Y c_j` as `t → ∞`, where
   `c_j = ∫_0^∞ e^{-λ s} p_j(s) ds` (`sfsConstant λ (sizeProb a u) j`);
3. for every `j ≥ 1`, `S_j(τ_N) / N → ν c_j` as `N → ∞`;
4. `e^{-λ t} M(t) → ν Y c_M` with `c_M = ∫_0^∞ e^{-λ s} (1 - p_0(s)) ds`
   (`burdenConstant λ (sizeProb a u)`);
5. `M(τ_N) / N → ν c_M`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 2.3 (the limit `Y`), Theorem 1, Eqs. (5) and (7), and Proposition 2,
Eqs. (9) and (10). -/
public theorem_wanted sfs_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun t ↦ exp (-(growthRate a u * t)) * popSize a ω t) atTop
          (𝓝 (martingaleLimit a u ω)) ∧
        (∀ j, 1 ≤ j → Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t j) atTop
          (𝓝 (ν * martingaleLimit a u ω * sfsConstant (growthRate a u) (sizeProb a u) j))) ∧
        (∀ j, 1 ≤ j → Tendsto (fun N : ℕ ↦ (sfs a ν ω (hittingTime a ω N) j : ℝ) / N) atTop
          (𝓝 (ν * sfsConstant (growthRate a u) (sizeProb a u) j))) ∧
        Tendsto (fun t ↦ exp (-(growthRate a u * t)) * totalMutations a ν ω t) atTop
          (𝓝 (ν * martingaleLimit a u ω * burdenConstant (growthRate a u) (sizeProb a u))) ∧
        Tendsto (fun N : ℕ ↦ (totalMutations a ν ω (hittingTime a ω N) : ℝ) / N) atTop
          (𝓝 (ν * burdenConstant (growthRate a u) (sizeProb a u)))

/-- **The hitting time of a large size is the deterministic approximation up to `o(1)`.** Let
`a > 0` be the rate of the exponential lifetimes and `u` an offspring law with mean
`m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k` summable), and let
`λ = growthRate a u = a (m - 1)` and `Y = martingaleLimit a u ω`. Then for `noiseLaw u`-almost
every `ω` that survives,
`τ_N - λ⁻¹ ln(N / Y) → 0` as `N → ∞`, where `λ⁻¹ ln(N / Y)` is the time `t_N` at which
`Y e^{λ t} = N`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Eq. (4) and Proposition 1, Eq. (8). -/
public theorem_wanted hittingTime_sub_log_tendsto {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun N : ℕ ↦
          hittingTime a ω N - Real.log (N / martingaleLimit a u ω) / growthRate a u) atTop
        (𝓝 0)

/-- **Explicit limits for the birth–death process.** Let `a > 0` be the rate of the
exponential lifetimes, `ν > 0` the mutation rate and `u` a birth–death offspring law,
`u_0 + u_2 = 1` with `u_0 < u_2`; let `p = u_0 / u_2`, `q = 1 - p` and `λ = growthRate a u`.
Then:

1. the extinction probability `P(Ω_∞ᶜ)` under `noiseLaw u` is `p`;
2. conditioned on survival, `Y = martingaleLimit a u` has the exponential law of rate `q`
   (mean `1 / q`);
3. for `noiseLaw u`-almost every `ω` that survives and every `j ≥ 1`,
   `e^{-λ t} S_j(t) → (ν q Y / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` and
   `S_j(τ_N) / N → (ν q / λ) ∑_{k ≥ 0} p^k / ((j + k)(j + k + 1))` (`bdSfsConstant p j`), while
   `e^{-λ t} M(t) → (ν Y / λ) ψ(p)` and `M(τ_N) / N → (ν / λ) ψ(p)`, with `ψ(0) = 1` and
   `ψ(p) = -q ln q / p` for `0 < p < 1` (`bdBurdenConstant p`).

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Section 2.2 (`p = u_0 / u_2`) and Corollary 1, Eqs. (13)–(17). -/
public theorem_wanted birthDeath_limits {a ν : ℝ} {u : PMF ℕ} (ha : 0 < a) (hν : 0 < ν)
    (hu : u 0 + u 2 = 1) (hlt : u 0 < u 2) :
    (noiseLaw u).real {ω | ¬ Survives a ω} = (u 0).toReal / (u 2).toReal ∧
      HasLaw (martingaleLimit a u)
        (expMeasure (1 - (u 0).toReal / (u 2).toReal)) (noiseLaw u)[|{ω | Survives a ω}] ∧
      ∀ᵐ ω ∂noiseLaw u, Survives a ω →
        (∀ j, 1 ≤ j →
          Tendsto (fun t ↦ exp (-(growthRate a u * t)) * sfs a ν ω t j) atTop
            (𝓝 (ν * (1 - (u 0).toReal / (u 2).toReal) * martingaleLimit a u ω /
              growthRate a u * bdSfsConstant ((u 0).toReal / (u 2).toReal) j)) ∧
          Tendsto (fun N : ℕ ↦ (sfs a ν ω (hittingTime a ω N) j : ℝ) / N) atTop
            (𝓝 (ν * (1 - (u 0).toReal / (u 2).toReal) / growthRate a u *
              bdSfsConstant ((u 0).toReal / (u 2).toReal) j))) ∧
        Tendsto (fun t ↦ exp (-(growthRate a u * t)) * totalMutations a ν ω t) atTop
          (𝓝 (ν * martingaleLimit a u ω / growthRate a u *
            bdBurdenConstant ((u 0).toReal / (u 2).toReal))) ∧
        Tendsto (fun N : ℕ ↦ (totalMutations a ν ω (hittingTime a ω N) : ℝ) / N) atTop
          (𝓝 (ν / growthRate a u * bdBurdenConstant ((u 0).toReal / (u 2).toReal)))

end WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted
