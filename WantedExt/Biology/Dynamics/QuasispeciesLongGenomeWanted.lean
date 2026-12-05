/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Long-genome limit of Eigen's quasispecies model: basins and trajectories

Deferred results on the infinite class system of Eigen's quasispecies model and on the
convergence of the finite model to it, in the notation of
`Domains.Biology.Dynamics.QuasispeciesLongGenome`. Fitnesses `f : ℕ → ℝ` are positive, with
`f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`; `a > 0` is the limit of `ℓ q`; `I(f)` is
`recordSet f a`; the infinite class system has the vector field `infiniteField f a`, its solutions
are those of `IsInfiniteSolution`, and its stationary probability vectors are those of
`IsStationaryProb`. For `i ∈ I(f)` there is exactly one stationary probability vector `ρⁱ` with
`ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ` (`existsUnique_isStationaryProb`).

The basins theorem is stated under the extra hypothesis that `f(i) e^{-a} ≠ 1` for every `i` with
`f(j) < f(i)` for all `j > i`. Without it the theorem as Dalmau states it fails: for `a = 1`,
`f(0) = e` and `f(k) = k / (k + 3)` for `k ≥ 1`, the index set `I(f)` is empty, so the theorem
asserts that every solution started in `E` tends to `0` coordinatewise, while the stationary
recursion with leading index `0` has a summable solution (its terms decay like `k⁻³`), which gives
a constant solution with `y₀ > 0`; this is not proved here.

Sources: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712: Section 2 (the models (Eig), (DM), (Eig∞), (DM∞)), Theorem 3.1 (basins of the
infinite system), Theorem 3.2 (convergence of trajectories) and the sentence after Theorem 3.3
(the analogous results for the discrete-time models).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.QuasispeciesLongGenome

@[expose] public section

namespace WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted

open Domains.Biology.Dynamics.QuasispeciesLongGenome Filter Topology
open scoped lp

/-- **Basin condition of the infinite quasispecies system.** For fitnesses `f : ℕ → ℝ`, a real
`a`, a sequence `y₀ : ℕ → ℝ` and an index `i`, with `I(f) = recordSet f a`: `y₀ₖ = 0` for every
`k ≤ j` and every `j ∈ I(f)` with `j < i`, and `y₀ₘ > 0` for some `m ≤ i` with `j < m` for every
`j ∈ I(f)` with `j < i`. -/
def InBasin (f : ℕ → ℝ) (a : ℝ) (y₀ : ℕ → ℝ) (i : ℕ) : Prop :=
  (∀ j ∈ recordSet f a, j < i → ∀ k ≤ j, y₀ k = 0) ∧
    ∃ m ≤ i, 0 < y₀ m ∧ ∀ j ∈ recordSet f a, j < i → j < m

/-- **Basins of attraction of the infinite quasispecies system.** Let `a > 0`, let `f : ℕ → ℝ` be
positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, such that `f(i) e^{-a} ≠ 1` for
every `i` with `f(j) < f(i)` for all `j > i`. For every `i ∈ I(f)` let `ρⁱ` be a stationary
probability vector with `ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`, and let `y` solve the infinite class system
with `y(0)` having nonnegative entries summing to one. Then, for every `i ∈ I(f)`, `yₖ(t) → ρⁱₖ`
for every `k` iff `y(0)` satisfies the basin condition `InBasin f a y(0) i`, and in that case
`∑ₖ |yₖ(t) - ρⁱₖ| → 0`. If `y(0)` satisfies the basin condition for no `i ∈ I(f)`, then
`yₖ(t) → 0` for every `k`.

Dalmau (2018), Theorem 3.1, states this without the condition on `f(i) e^{-a}`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Theorem 3.1. -/
theorem_wanted eigen_infinite_basins {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1))
    (hne : ∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ i ∈ recordSet f a, IsStationaryProb f a (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i)
    {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y) (hy0 : ∀ k, 0 ≤ y 0 k)
    (hy1 : ∑' k, y 0 k = 1) :
    (∀ i ∈ recordSet f a,
      ((∀ k, Tendsto (fun t => y t k) atTop (𝓝 (ρ i k))) ↔ InBasin f a (y 0) i) ∧
      (InBasin f a (y 0) i → Tendsto (fun t => ∑' k, |y t k - ρ i k|) atTop (𝓝 0))) ∧
    ((∀ i ∈ recordSet f a, ¬ InBasin f a (y 0) i) →
      ∀ k, Tendsto (fun t => y t k) atTop (𝓝 0))

/-- **Basins of attraction of the infinite deterministic Moran quasispecies model.** Under the
hypotheses of `eigen_infinite_basins` on `a`, `f` and the vectors `ρⁱ`, let `y : ℕ → ℕ → ℝ` have
`y(0)` with nonnegative entries summing to one and
`yₖ(n + 1) = ∑_{i=0}^{k} yᵢ(n) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(n) f(i)` for all `n`
and `k`.
Then, for every `i ∈ I(f)`, `yₖ(n) → ρⁱₖ` for every `k` iff `InBasin f a y(0) i`, and in that case
`∑ₖ |yₖ(n) - ρⁱₖ| → 0`; if `y(0)` satisfies the basin condition for no `i ∈ I(f)`, then
`yₖ(n) → 0` for every `k`.

Dalmau (2018) states this, by analogy with Theorem 3.1, without the condition on `f(i) e^{-a}`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Section 2 (the model (DM∞)) and the sentence after Theorem 3.3. -/
theorem_wanted moran_infinite_basins {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1))
    (hne : ∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) {ρ : ℕ → ℕ → ℝ}
    (hρ : ∀ i ∈ recordSet f a, IsStationaryProb f a (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i)
    {y : ℕ → ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hy : ∀ n k, y (n + 1) k = (∑ i ∈ Finset.range (k + 1), y n i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, y n i * f i) :
    (∀ i ∈ recordSet f a,
      ((∀ k, Tendsto (fun n => y n k) atTop (𝓝 (ρ i k))) ↔ InBasin f a (y 0) i) ∧
      (InBasin f a (y 0) i → Tendsto (fun n => ∑' k, |y n k - ρ i k|) atTop (𝓝 0))) ∧
    ((∀ i ∈ recordSet f a, ¬ InBasin f a (y 0) i) →
      ∀ k, Tendsto (fun n => y n k) atTop (𝓝 0))

/-- **Convergence of the trajectories of Eigen's model in the long-genome limit.** Let `κ ≥ 2`,
`a > 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`.
Let `ℓₙ → ∞` and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. For every `n` let `xₙ` solve Eigen's
system for the classes `{0, …, ℓₙ}`, the fitnesses `f(0), …, f(ℓₙ)` and the class mutation matrix
with parameters `κ`, `ℓₙ`, `qₙ`, on `t ≥ 0`, with `xₙ(0)` having nonnegative entries summing to
one; write `xₙ,ₖ = 0` for `k > ℓₙ`. Let `y` solve the infinite class system with `y(0)` having
nonnegative entries summing to one. If `xₙ,ₖ(0) → yₖ(0)` for every `k`, then for every `k` and
every `T`, `xₙ,ₖ(t) → yₖ(t)` uniformly for `t ∈ [0, T]`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Theorem 3.2. -/
theorem_wanted tendstoUniformlyOn_eigen_trajectory {κ : ℕ} (hκ : 2 ≤ κ) {f : ℕ → ℝ} {a : ℝ}
    (ha : 0 < a) (hf0 : ∀ k, 0 < f k) (hmax : ∀ k, 0 < k → f k < f 0)
    (hlim : Tendsto f atTop (𝓝 1)) {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : ∀ n, 0 < q n ∧ q n < 1)
    (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) {x : ∀ n, ℝ → Fin (ℓ n + 1) → ℝ}
    (hx : ∀ n t, 0 ≤ t →
      HasDerivAt (x n) (eigenField (fun i => f i) (mutationMatrix κ (ℓ n) (q n)) (x n t)) t)
    (hx0 : ∀ n i, 0 ≤ x n 0 i) (hx1 : ∀ n, ∑ i, x n 0 i = 1) {y : ℝ → ℓ¹(ℕ, ℝ)}
    (hy : IsInfiniteSolution f a y) (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : ∑' k, y 0 k = 1)
    (hinit : ∀ k, Tendsto (fun n => if h : k < ℓ n + 1 then x n 0 ⟨k, h⟩ else 0) atTop
      (𝓝 (y 0 k))) (k : ℕ) (T : ℝ) :
    TendstoUniformlyOn (fun n t => if h : k < ℓ n + 1 then x n t ⟨k, h⟩ else 0)
      (fun t => y t k) atTop (Set.Icc 0 T)

end WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted
