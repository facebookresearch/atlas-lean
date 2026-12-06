/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Information limits for community recovery from local measurements

Sharp sample-size thresholds for exact recovery of binary labels from noisy local parity
measurements, in the model of `Domains.Biology.ComputationalBiology.CommunityRecoveryLocality`.
Fix an error rate `0 < θ < 1/2` and `ε > 0`. Along a sequence of problems of growing size `n`,
with expected total sample size `m`:

* if eventually `m < (1 - ε) m*`, the worst-case error probability `P_e(ψ)` of every sequence of
  estimators `ψ` tends to `1`;
* if eventually `m ≥ (1 + ε) m*` (and, for rings and `L`-wise samples, the locality radius
  satisfies `r ≥ c (log n) ^ 3` for some `c > 0`), some sequence of estimators has worst-case
  error probability tending to `0`.

The thresholds are:

* rings: `m* = n log n / (2 (1 - e^{-KL(1/2 ‖ θ)}))`;
* lines with `r = ⌊n ^ β⌋` and `0 < β < 1`:
  `m* = max (1/2) β · n log n / (1 - e^{-KL(1/2 ‖ θ)})`;
* `k × k` grids with `n = k²` and radius `n ^ β`, `0 < β < 1/2`:
  `m* = max (1/2) (4 β) · n log n / (1 - e^{-KL(1/2 ‖ θ)})`;
* `L`-wise samples on the `L`-cliques of a ring, with per-vertex error `0 < p < 1/2`:
  `m* = n log n / (L (1 - e^{-D(P₀, P₁)}))`, with `D` the Chernoff information of the laws
  `P₀` and `P₁`.

The source proves the achievability parts for two specific algorithms (Spectral-Expanding and
Spectral-Stitching, and their `L`-wise versions) that run in nearly linear time and converge
within `O(log n)` iterations, under `r ≳ log³ n` and `r ≥ n ^ δ` respectively; the statements
here record the existence of estimators with vanishing worst-case error, without running-time
or iteration bounds.

## References

* Yuxin Chen, Govinda Kamath, Changho Suh and David Tse, "Community Recovery in Graphs with
  Locality", ICML 2016, PMLR 48; preprint arXiv:1602.03828, Theorems 1–2, Section 4.2,
  equations (13)–(14), and Theorem 5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open scoped NNReal

/-- **Converse of the information limit on rings.** Fix an error rate `θ` with `0 < θ < 1/2`,
`ε > 0`, locality radii `r n` and sampling rates `λ n ≥ 0`. If eventually the expected sample
size `m = λ |E(R_r)|` of the ring `ringGraph n (r n)` is less than `(1 - ε) m*`, with
`m* = ringThreshold n θ = n log n / (2 (1 - e^{-KL(1/2 ‖ θ)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1 (converse part), equation (6). -/
theorem_wanted ringGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, sampleSize (ringGraph n (r n)) (lam n) < (1 - ε) * ringThreshold n θ)
    (ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
      atTop (𝓝 1)

/-- **Achievability of the information limit on rings.** Fix an error rate `θ` with
`0 < θ < 1/2`, `ε > 0`, `c > 0`, locality radii `r n` and sampling rates `λ n ≥ 0`. If eventually
`r n ≥ c (log n) ^ 3` and the expected sample size `m = λ |E(R_r)|` of the ring
`ringGraph n (r n)` is at least `(1 + ε) m*`, with `m* = ringThreshold n θ`, then there are
estimators `ψ n` whose worst-case error probability `P_e(ψ n)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1 (achievability part), equations (5)–(6). -/
theorem_wanted ringGraph_exists_worstCaseError_tendsto_zero {θ : unitInterval}
    (hθ₀ : 0 < (θ : ℝ)) (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 < c)
    (r : ℕ → ℕ) (lam : ℕ → ℝ≥0) (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, (1 + ε) * ringThreshold n θ ≤ sampleSize (ringGraph n (r n)) (lam n)) :
    ∃ ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
        atTop (𝓝 0)

/-- **Converse of the information limit on lines.** Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1`, `ε > 0` and sampling rates `λ n ≥ 0`, and take the line
`lineGraph n ⌊n ^ β⌋`. If eventually its expected sample size `m = λ |E|` is less than
`(1 - ε) m*`, with `m* = lineThreshold n β θ = max (1/2) β · n log n / (1 - e^{-KL(1/2 ‖ θ)})`,
then for every sequence of estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends
to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (1), equation (10), converse part. -/
theorem_wanted lineGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {ε : ℝ} (hε : 0 < ε)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, sampleSize (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) <
      (1 - ε) * lineThreshold n β θ)
    (ψ : ∀ n : ℕ, ((lineGraph n ⌊(n : ℝ) ^ β⌋₊).edgeSet → SampleList Bool) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (pairwiseLaw (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) θ) (ψ n))
      atTop (𝓝 1)

/-- **Achievability of the information limit on lines.** Fix an error rate `θ` with
`0 < θ < 1/2`, an exponent `β` with `0 < β < 1`, `ε > 0` and sampling rates `λ n ≥ 0`, and take
the line `lineGraph n ⌊n ^ β⌋`. If eventually its expected sample size `m = λ |E|` is at least
`(1 + ε) m*`, with `m* = lineThreshold n β θ`, then there are estimators `ψ n` whose worst-case
error probability `P_e(ψ n)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (1), equation (10), achievability part. -/
theorem_wanted lineGraph_exists_worstCaseError_tendsto_zero {θ : unitInterval}
    (hθ₀ : 0 < (θ : ℝ)) (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {ε : ℝ}
    (hε : 0 < ε) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, (1 + ε) * lineThreshold n β θ ≤
      sampleSize (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n)) :
    ∃ ψ : ∀ n : ℕ, ((lineGraph n ⌊(n : ℝ) ^ β⌋₊).edgeSet → SampleList Bool) → Fin n → Bool,
      Tendsto
        (fun n => worstCaseError (pairwiseLaw (lineGraph n ⌊(n : ℝ) ^ β⌋₊) (lam n) θ) (ψ n))
        atTop (𝓝 0)

/-- **Converse of the information limit on grids.** Fix an error rate `θ` with `0 < θ < 1/2`, an
exponent `β` with `0 < β < 1/2`, `ε > 0` and sampling rates `λ k ≥ 0`, and take the grid
`gridGraph k ((k²) ^ β)` on `n = k²` vertices. If eventually its expected sample size
`m = λ |E|` is less than `(1 - ε) m*`, with
`m* = gridThreshold (k²) β θ = max (1/2) (4 β) · n log n / (1 - e^{-KL(1/2 ‖ θ)})`, then for every
sequence of estimators `ψ k` the worst-case error probability `P_e(ψ k)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (2), equation (11), converse part. -/
theorem_wanted gridGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) <
      (1 - ε) * gridThreshold (k ^ 2) β θ)
    (ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
      Fin k × Fin k → Bool) :
    Tendsto
      (fun k => worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ)
        (ψ k)) atTop (𝓝 1)

/-- **Achievability of the information limit on grids.** Fix an error rate `θ` with
`0 < θ < 1/2`, an exponent `β` with `0 < β < 1/2`, `ε > 0` and sampling rates `λ k ≥ 0`, and take
the grid `gridGraph k ((k²) ^ β)` on `n = k²` vertices. If eventually its expected sample size
`m = λ |E|` is at least `(1 + ε) m*`, with `m* = gridThreshold (k²) β θ`, then there are
estimators `ψ k` whose worst-case error probability `P_e(ψ k)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 2 (2), equation (11), achievability part. -/
theorem_wanted gridGraph_exists_worstCaseError_tendsto_zero {θ : unitInterval}
    (hθ₀ : 0 < (θ : ℝ)) (hθ₁ : (θ : ℝ) < 1 / 2) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ k in atTop, (1 + ε) * gridThreshold (k ^ 2) β θ ≤
      sampleSize (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k)) :
    ∃ ψ : ∀ k : ℕ, ((gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)).edgeSet → SampleList Bool) →
        Fin k × Fin k → Bool,
      Tendsto
        (fun k => worstCaseError (pairwiseLaw (gridGraph k (((k ^ 2 : ℕ) : ℝ) ^ β)) (lam k) θ)
          (ψ k)) atTop (𝓝 0)

/-- **Converse of the information limit for `L`-wise samples on rings.** Fix `L ≥ 2`, a
per-vertex error rate `p` with `0 < p < 1/2`, `ε > 0`, locality radii `r n` and sampling rates
`λ n ≥ 0`, and take as hyperedges the `L`-cliques `ringCliques n (r n) L` of the ring. If
eventually the expected sample size `m = λ |H|` is less than `(1 - ε) m*`, with
`m* = lwiseThreshold n L p = n log n / (L (1 - e^{-D(P₀, P₁)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14), and Theorem 5, converse part. -/
theorem_wanted ringCliques_worstCaseError_tendsto_one {L : ℕ} (hL : 2 ≤ L) {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℕ)
    (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, lwiseSampleSize (ringCliques n (r n) L) (lam n) <
      (1 - ε) * lwiseThreshold n L p)
    (ψ : ∀ n : ℕ, (ringCliques n (r n) L → SampleList (Fin L → Bool)) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (lwiseLaw (ringCliques n (r n) L) (lam n) p) (ψ n))
      atTop (𝓝 1)

/-- **Achievability of the information limit for `L`-wise samples on rings.** Fix `L ≥ 2`, a
per-vertex error rate `p` with `0 < p < 1/2`, `ε > 0`, `c > 0`, locality radii `r n` and sampling
rates `λ n ≥ 0`, and take as hyperedges the `L`-cliques `ringCliques n (r n) L` of the ring. If
eventually `r n ≥ c (log n) ^ 3` and the expected sample size `m = λ |H|` is at least
`(1 + ε) m*`, with `m* = lwiseThreshold n L p`, then there are estimators `ψ n` whose worst-case
error probability `P_e(ψ n)` tends to `0`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Section 4.2, equations (13)–(14), and Theorem 5, achievability part. -/
theorem_wanted ringCliques_exists_worstCaseError_tendsto_zero {L : ℕ} (hL : 2 ≤ L)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε)
    {c : ℝ} (hc : 0 < c) (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hr : ∀ᶠ n : ℕ in atTop, c * Real.log n ^ 3 ≤ r n)
    (hm : ∀ᶠ n in atTop, (1 + ε) * lwiseThreshold n L p ≤
      lwiseSampleSize (ringCliques n (r n) L) (lam n)) :
    ∃ ψ : ∀ n : ℕ, (ringCliques n (r n) L → SampleList (Fin L → Bool)) → Fin n → Bool,
      Tendsto (fun n => worstCaseError (lwiseLaw (ringCliques n (r n) L) (lam n) p) (ψ n))
        atTop (𝓝 0)

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
