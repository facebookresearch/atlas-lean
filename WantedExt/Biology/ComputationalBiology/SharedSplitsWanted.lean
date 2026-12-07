/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Proportion of trees sharing splits with a fixed tree

Let `UB(n)` be the unrooted binary phylogenetic trees on `n` labeled leaves, up to
label-preserving isomorphism; there are `(2 n - 5)‼` of them (`nat_card_unrootedBinaryTree`).
A split of a tree is the bipartition of the leaves obtained by deleting one edge; it is
non-trivial when both sides have at least two leaves. A binary tree on `n` leaves has
`n - 3` non-trivial splits, while an arbitrary (possibly non-binary) phylogenetic tree `T₀`
on `n` leaves has `i₀` non-trivial splits for some `i₀ ≤ n - 3`, one per internal edge.

For a fixed split system `S₀` (the non-trivial splits of `T₀`, each stored by its side away
from a reference leaf `a`), `πₖ(S₀)` is the proportion of trees in `UB(n)` sharing at least
`k` non-trivial splits with `S₀`.

de Jong, McLeod and Steel (2015, Section 3, "Shared Splits"): `πₖ(S₀) ≤ 1 / (2 ^ k * k !)`
for `k = 1, …, i₀`, and `πₖ(S₀) = 0` for `k > i₀`, where `i₀ = S₀.card`. In particular, a
uniformly random binary tree shares a non-trivial split with a fixed tree with probability at
most `1 / 2`.

Trees are `UnrootedBinaryTree` up to `UnrootedBinaryTree.Iso`; the proportion is over
isomorphism classes as in `uniformProb`; each shared split is counted once, by its side away
from a reference leaf (as in `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`). `S₀` is a
pairwise compatible (`Compatible`) family of non-trivial sides away from `a`, the split system
of an arbitrary phylogenetic tree `T₀` (which need not be binary); the binary case is the
instance `S₀ = (clusterSet T₀ a).filter (IsNontrivialSplit n)` with `i₀ = n - 3`.

Sources: J. V. de Jong, J. C. McLeod and M. Steel, "Neighbourhoods of phylogenetic trees:
exact and asymptotic counts", arXiv:1508.03774 (2015), Section 3, "Shared Splits",
https://doi.org/10.48550/arXiv.1508.03774. Published version: SIAM Journal on Discrete
Mathematics 30 (2016) 2265–2287, https://doi.org/10.1137/15m1035070.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.ComputationalBiology.CherryDistribution

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SharedSplitsWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open scoped Nat

/-- A side `A` of taxa is a **non-trivial split** `A | Aᶜ` when both sides have at least two
leaves. -/
def IsNontrivialSplit (n : ℕ) (A : Finset (Fin n)) : Prop :=
  2 ≤ A.card ∧ 2 ≤ Aᶜ.card

/-- Decidability of `IsNontrivialSplit`, by unfolding to the decidable card bounds. -/
instance (n : ℕ) : DecidablePred (IsNontrivialSplit n) := fun A => by
  unfold IsNontrivialSplit
  infer_instance

/-- The number of non-trivial splits of `S₀` displayed by `T`: the non-trivial sides away from
the reference leaf `a` lying in both `S₀` and the cluster set of `T`. Each split is counted
once, by its side away from `a` (as in `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`). -/
noncomputable def sharedSplitCount (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (T : UnrootedBinaryTree (Fin n)) : ℕ :=
  ((S₀ ∩ clusterSet T a).filter (IsNontrivialSplit n)).card

/-- The isomorphism classes of trees on `n` taxa sharing at least `k` non-trivial splits
with `S₀`. -/
def classesSharing (n : ℕ) (a : Fin n) (S₀ : Finset (Finset (Fin n))) (k : ℕ) :
    Set (TreeClass n) :=
  {q | ∃ T : UnrootedBinaryTree (Fin n), Quot.mk _ T = q ∧ k ≤ sharedSplitCount n a S₀ T}

/-- `πₖ(S₀)`: the proportion of trees in `UB(n)` sharing at least `k` non-trivial splits with
`S₀`, under the uniform model on isomorphism classes. -/
noncomputable def sharedSplitProportion (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (k : ℕ) : ℝ :=
  (Nat.card (classesSharing n a S₀ k) : ℝ) / Nat.card (TreeClass n)

/-- **Shared splits** (de Jong, McLeod and Steel 2015, Section 3, "Shared Splits"): for a fixed
split system `S₀` on `n ≥ 3` leaves — a pairwise compatible family of non-trivial sides away
from `a`, the non-trivial splits of an arbitrary (possibly non-binary) phylogenetic tree `T₀`
with `i₀ = S₀.card` internal edges — the proportion `πₖ(S₀)` of trees in `UB(n)` sharing at
least `k` non-trivial splits with `S₀` is at most `1 / (2 ^ k * k !)` for `1 ≤ k ≤ i₀`, and
`0` for `k > i₀`. The case `k = 1` gives the `1 / 2` bound. The binary case is the instance
`S₀ = (clusterSet T₀ a).filter (IsNontrivialSplit n)` with `i₀ = n - 3`.

Sources: arXiv:1508.03774, Section 3, "Shared Splits",
https://doi.org/10.48550/arXiv.1508.03774; SIAM Journal on Discrete Mathematics 30 (2016)
2265–2287, https://doi.org/10.1137/15m1035070. -/
public theorem_wanted sharedSplitProportion_bounds (n : ℕ) (hn : 3 ≤ n) (a : Fin n)
    (S₀ : Finset (Finset (Fin n)))
    (hcompat : ∀ C ∈ S₀, ∀ D ∈ S₀, Compatible C D)
    (hnontrivial : ∀ C ∈ S₀, IsNontrivialSplit n C)
    (haway : ∀ C ∈ S₀, a ∉ C) :
    (∀ k : ℕ, 1 ≤ k → k ≤ S₀.card →
      sharedSplitProportion n a S₀ k ≤ 1 / ((2 ^ k * k ! : ℕ) : ℝ)) ∧
      ∀ k : ℕ, S₀.card < k → sharedSplitProportion n a S₀ k = 0

end WantedExt.Biology.ComputationalBiology.SharedSplitsWanted
