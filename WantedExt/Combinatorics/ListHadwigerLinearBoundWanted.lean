/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# List linear Hadwiger conjecture
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.ListHadwigerLinearBoundWanted

/-! Source record `OPG-59943`. -/

/-- A branch-set model of a complete graph minor: `t` nonempty, connected, pairwise disjoint
vertex sets, with an edge between each two distinct branch sets. -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ branch : Fin t → Set V,
    (∀ i, (branch i).Nonempty) ∧
      (∀ i, (G.induce (branch i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (branch i) (branch j)) ∧
      ∀ i j, i ≠ j →
        ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

/-- A graph is `k`-list-colorable when every assignment of lists of exactly `k` natural-number
colors admits a proper coloring chosen from those lists. -/
def IsListColorable {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ lists : V → Finset ℕ, (∀ v, (lists v).card = k) →
    ∃ color : V → ℕ,
      (∀ v, color v ∈ lists v) ∧
        ∀ u v, G.Adj u v → color u ≠ color v

/-- There is an absolute constant `c ≥ 1` such that every finite `K_t`-minor-free graph is
`c * t`-list-colorable.

The constant is taken to be a natural number; this is equivalent to allowing a real constant and
rounding it up. The conventional parameter range is `1 ≤ t`.
-/
def conjecture : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧
    ∀ (t : ℕ), 1 ≤ t →
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        ¬ HasCliqueMinor G t → IsListColorable G (c * t)

/--
Claimed to hold (unrefereed): The registered target is reported, unrefereed. Repo: exists natural c>=1 such that
for all t>=1 every finite K_t-minor-free graph is (c t)-list-colourable (lists of exactly ct
naturals). That is the linear list Hadwiger conjecture; matches. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: Y. Gu,
R. Xu, "A shorter proof of the linear list Hadwiger conjecture", arXiv:2610.01946: every
K_t-minor-free graph is O(t)-choosable, https://arxiv.org/abs/2610.01946. Moved from
`OpenConjectures/Combinatorics/ListHadwigerLinearBound`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ListHadwigerLinearBoundWanted
