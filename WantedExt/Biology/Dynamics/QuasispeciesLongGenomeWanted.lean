/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.QuasispeciesLongGenome
public import Domains.Biology.Dynamics.QuasispeciesLongGenomeEigenInfiniteBasins

/-!
# Long-genome limit of Eigen's quasispecies model: basins of the infinite system

Deferred results on the long-time behaviour of the infinite class system of Eigen's quasispecies
model and of its deterministic Moran version, in the notation of
`Domains.Biology.Dynamics.QuasispeciesLongGenome`. Fitnesses `f : ℕ → ℝ` are positive, with
`f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and `a > 0` is the limit of `ℓ q`. The index set `I(f)`
consists of the `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`; for `i ∈ I(f)`
there is exactly one stationary probability vector `ρⁱ` of the infinite class system with
`ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ` (`existsUnique_isStationaryProb`).

## Main statements

* `eigen_infinite_basins`: the basin of each `ρⁱ`, `i ∈ I(f)`, for the infinite class system;
  outside every basin, under the extra hypothesis that `f(i) e^{-a} ≠ 1` for every `i` with
  `f(j) < f(i)` for all `j > i`, every coordinate tends to `0`.
* `moran_infinite_basins`: the same for the infinite deterministic Moran model.

The extra hypothesis is needed only for the last clause (not proved here): a strict record `b`
with `f(b) e^{-a} = 1` lies above every element of `I(f)`, and for `a = 1`, `f(0) = e` and
`f(k) = k / (k + 3)` for `k ≥ 1`, where `I(f)` is empty, the stationary recursion with leading
index `0` has a summable solution, which gives a constant solution started in `E` with `y₀ > 0`.

## References

* J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017):
  Section 2 (the models (Eig∞) and (DM∞)), Theorem 3.1 (basins of the infinite system) and the
  sentence after Theorem 3.3 (the analogous results for the discrete-time models).
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted

open Domains.Biology.Dynamics.QuasispeciesLongGenome Filter Topology
open scoped lp

/-- **Basins of attraction of the infinite deterministic Moran quasispecies model.** Let `a > 0`,
let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, and let
`I(f)` be the set of `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`. For every
`i ∈ I(f)` let `ρⁱ` be a stationary probability vector of the infinite class system with
`ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`, and let `i⁻` be the largest element of `I(f)` smaller than `i`, or
`-1` if there is none. Let `y : ℕ → ℕ → ℝ` have `y(0)` with nonnegative entries summing to one
and `yₖ(n + 1) = ∑_{i=0}^{k} yᵢ(n) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(n) f(i)` for all `n`
and `k`. Then, for every `i ∈ I(f)`, `yₖ(n) → ρⁱₖ` as `n → ∞` for every `k` iff `yₖ(0) = 0` for
every `k ≤ i⁻` and `yₘ(0) > 0` for some `m` with `i⁻ < m ≤ i`; in that case
`∑ₖ |yₖ(n) - ρⁱₖ| → 0`. If moreover `f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all
`j > i`, and `y(0)` satisfies that condition for no `i ∈ I(f)`, then `yₖ(n) → 0` for every `k`.

Dalmau (2017) states this, by analogy with Theorem 3.1, with the last clause without the
condition on `f(i) e^{-a}`; the condition corrects it.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the model (DM∞)) and the sentence after Theorem 3.3. -/
theorem_wanted moran_infinite_basins {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1)) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ i ∈ recordSet f a, IsStationaryProb f a (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i)
    {y : ℕ → ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hy : ∀ n k, y (n + 1) k = (∑ i ∈ Finset.range (k + 1), y n i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, y n i * f i) :
    (∀ i ∈ recordSet f a,
      ((∀ k, Tendsto (fun n => y n k) atTop (𝓝 (ρ i k))) ↔ InBasin f a (y 0) i) ∧
      (InBasin f a (y 0) i → Tendsto (fun n => ∑' k, |y n k - ρ i k|) atTop (𝓝 0))) ∧
    ((∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) →
      (∀ i ∈ recordSet f a, ¬ InBasin f a (y 0) i) →
      ∀ k, Tendsto (fun n => y n k) atTop (𝓝 0))

end WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted
