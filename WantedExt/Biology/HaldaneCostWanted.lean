/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Selection
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace WantedExt.Biology.HaldaneCostWanted

open MathlibExt.Biology.PopulationGenetics.Selection
open Filter Asymptotics
open scoped Topology

/-- **Cost of a gene substitution under haploid selection.** Two haploid types A and a are
under haploid selection (`select`) in which `1 - k` of a survive for every one of A, with
fitnesses `![1, 1 - k]` and `0 < k ≤ 1`. Let `qₙ` be the frequency of a in generation `n`,
starting from the frequencies `![p₀, 1 - p₀]` with `0 < p₀ ≤ 1`. Then
`q_{n+1} = (1 - k) qₙ / (1 - k qₙ)`; the total `D = k ∑ₙ qₙ` of the fractions of selective deaths
`k qₙ` is finite; and for fixed `p₀`, `D = -ln p₀ + O(k)` as `k → 0` from above.

Source: J. B. S. Haldane, "The cost of natural selection", Journal of Genetics 55 (1957),
511–524, section "Selection in haploid, clonal, or self-fertilizing organisms, or for maternally
inherited cytoplasmic characters", pp. 514–516, (1)–(3), https://doi.org/10.1007/BF02984069. -/
public theorem_wanted cost_of_gene_substitution (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀_le : p₀ ≤ 1) :
    (∀ k : ℝ, 0 < k → k ≤ 1 → ∀ n : ℕ,
      ((fun p => select p ![1, 1 - k])^[n + 1] ![p₀, 1 - p₀]) 1 =
        (1 - k) * ((fun p => select p ![1, 1 - k])^[n] ![p₀, 1 - p₀]) 1 /
          (1 - k * ((fun p => select p ![1, 1 - k])^[n] ![p₀, 1 - p₀]) 1)) ∧
    (∀ k : ℝ, 0 < k → k ≤ 1 →
      Summable fun n : ℕ => ((fun p => select p ![1, 1 - k])^[n] ![p₀, 1 - p₀]) 1) ∧
    (fun k : ℝ => k * (∑' n : ℕ, ((fun p => select p ![1, 1 - k])^[n] ![p₀, 1 - p₀]) 1) +
        Real.log p₀) =O[𝓝[>] 0] fun k => k

end WantedExt.Biology.HaldaneCostWanted
