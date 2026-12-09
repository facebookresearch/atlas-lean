/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

open Filter Topology

namespace WantedExt.Economics.ProductionNetworkDegreeBoundsWanted

noncomputable def maskedExpenditure (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n i j : ℕ) : ℝ :=
  if j ∈ S n i then α i j else 0

noncomputable def normalizedIndegree (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ n then
    (∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n
  else 0

noncomputable def normalizedOutdegree (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ n then
    (∑ i ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n
  else 0

/-- **Indegree and outdegree bounds in large production networks.**
Let `α i j` be nonnegative exponents with `∑' j, α i (j + 1) ≤ θ` for every `i ≥ 1`,
for some `θ ≤ 1`; the shift `j + 1` sums over `j ≥ 1`, and `Summable` is required
explicitly since `∑'` vanishes on non-summable series. Suppose that, for every `j ≥ 1`,
the average exogenous outdegree `(∑ i ∈ Finset.Icc 1 n, α i j) / n` tends to `αbar j`
as `n → ∞` (Assumption 5′). For each `n`, let `S n i` be any finite supplier set with
`S n i ⊆ Finset.Icc 1 n` (the network `S(n)`, totalized to all `n` and `i`).
Write `maskedExpenditure α S n i j = α i j` if `j ∈ S n i` and `0` otherwise.
The normalized indegrees and outdegrees are
`normalizedIndegree α S n i = (∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n`
for `1 ≤ i ≤ n` and
`normalizedOutdegree α S n j = (∑ i ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n`
for `1 ≤ j ≤ n`, with value `0` for `i, j > n` (and for the dummy index `0`).
Then, for every choice of networks: (1)
`sSup (Set.range (normalizedIndegree α S n ·)) ≤ θ / n` for every `n`, so the indegrees
tend to `0` uniformly in `i`; (2)
`Filter.limsup (normalizedOutdegree α S · j) atTop ≤ αbar j` for every `j ≥ 1`.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899: Section 6.2, the normalized
indegrees and outdegrees, Assumption 5′ and Theorem 10, parts 1 and 2, pp. 61–62,
and their proofs in Appendix A, pp. 79–80. -/
theorem_wanted productionNetwork_indegreeOutdegreeBounds
    (θ : ℝ) (hθ : θ ≤ 1)
    (α : ℕ → ℕ → ℝ)
    (h_nonneg : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ α i j)
    (h_sum : ∀ i, 1 ≤ i →
      Summable (fun j : ℕ => α i (j + 1)) ∧ ∑' j, α i (j + 1) ≤ θ)
    (αbar : ℕ → ℝ)
    (h_avg : ∀ j, 1 ≤ j →
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, α i j) / n) atTop (𝓝 (αbar j)))
    (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ n i j, j ∈ S n i → 1 ≤ j ∧ j ≤ n) :
    (∀ n, sSup (Set.range (fun i => normalizedIndegree α S n i)) ≤ θ / n) ∧
    TendstoUniformly (fun n : ℕ => fun i : ℕ => normalizedIndegree α S n i)
      (fun _ => 0) atTop ∧
    ∀ j, 1 ≤ j →
      Filter.limsup (fun n => normalizedOutdegree α S n j) atTop ≤ αbar j

end WantedExt.Economics.ProductionNetworkDegreeBoundsWanted
