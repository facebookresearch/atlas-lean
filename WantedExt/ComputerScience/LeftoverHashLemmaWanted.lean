/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import CSLibExt.Security.QuantitativeInformationFlow
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Sqrt

/-!
# Leftover hash lemma

D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.10.4, Theorem 8.11 (numbered the same in version 0.4, 2017, Section 8.10.4).

The guessing probability $\max_x \Pr[s = x]$ of a source is its prior vulnerability
`Cslib.Security.QuantitativeInformationFlow.vulnerability`, the universal hash hypothesis is
`Cslib.Crypto.BoundedUniversalHashing.IsBoundedUniversal`, and the statistical distance is
CSLib's `dist` on `PMF`, which is Boneh and Shoup's Definition 3.5. Mutual independence of
`k, s₁, …, sₘ` is their product joint law: the sources have a joint law `ν` on `Fin m → S` whose
masses are the products of the masses of their laws `μ i`, and the key is drawn uniformly and
independently of them.
-/

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

/-- **Leftover hash lemma.** Let $H$ be a keyed hash function over finite sets $(K, S, T)$ that
is a $(1 + \alpha)/N$-UHF, where $N = |T|$. Let $k, s_1, \dots, s_m$ be mutually independent
random variables, where $k$ is uniformly distributed over $K$ and each $s_i$ has law $\mu_i$ with
guessing probability at most $\gamma$. Then the statistical distance between
$(k, H(k, s_1), \dots, H(k, s_m))$ and the uniform distribution on $K \times T^m$ is at most
$\frac{m}{2}\sqrt{N\gamma + \alpha}$.

The joint law of $(s_1, \dots, s_m)$ is a law $\nu$ on $S^m$ whose masses are the products of
those of $\mu_1, \dots, \mu_m$, and $k$ is drawn independently of it.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
Theorem 8.11. -/
theorem_wanted leftoverHash {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) {m : ℕ} (μ : Fin m → PMF S)
    (hγ : ∀ i, vulnerability (μ i) ≤ γ) (ν : PMF (Fin m → S))
    (hν : ∀ s, ν s = ∏ i, μ i (s i)) :
    dist ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν.map fun s => (k, fun i => H k (s i)))
      (Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T))) ≤
      (m : ℝ) / 2 * Real.sqrt (Fintype.card T * γ + α)

end Cslib.Crypto.LeftoverHash

end
