/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.PopulationGenetics.TaxonDeletion
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Nat.Log

/-!
# Logarithmic disentangling bound for phylogenetic tree mixtures

Rooted trees use the existing binary-hierarchy model. Intersecting every cluster with the
chosen taxa and removing empty clusters gives the induced rooted topology, with degree-two
vertices suppressed. Unrooted restrictions use their complete displayed-quartet sets, which
determine the induced topology. Restrictions to fewer than three rooted or four unrooted taxa
have the unique small topology; the empty rooted restriction is the empty hierarchy.

Mixtures are multisets, retaining multiplicities and forgetting component order. The
disentangling numbers are the least uniform bounds on the size of a distinguishing taxon set,
equivalently the suprema of the least distinguishing sizes over all distinct mixtures and
finite label sets. They take values in `ℕ∞`, so an absent finite uniform bound is infinite.
-/

@[expose] public section

namespace WantedExt.Biology.LogarithmicDisentanglingBoundWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.TaxonDeletion (restrictClusters)

/-- The quartets of `T` on `K`: the quadruples `(a, b, c, d)` of distinct taxa of `K` such that
`T` displays `ab|cd`. -/
def unrootedRestriction {n : ℕ} (T : UnrootedBinaryTree (Fin n)) (K : Finset (Fin n)) :
    Set (Fin n × Fin n × Fin n × Fin n) :=
  {q | q.1 ∈ K ∧ q.2.1 ∈ K ∧ q.2.2.1 ∈ K ∧ q.2.2.2 ∈ K ∧
    [q.1, q.2.1, q.2.2.1, q.2.2.2].Nodup ∧
    DisplaysQuartet T q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- `RD(r)`: the least `k ∈ ℕ ∪ {∞}` such that for every `n` and every two distinct multisets of
`r` rooted binary phylogenetic trees on the taxa `{1, …, n}` (binary cluster hierarchies), some
set `K` of at most `k` taxa tells them apart: restricting every tree to `K` (intersecting its
clusters with `K` and removing the empty set) gives different multisets. It is `∞` when no
finite bound exists (Sullivant, the paragraph before Proposition 3). -/
noncomputable def rootedDisentanglingNumber (r : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∀ (n : ℕ)
    (S₁ S₂ : Multiset {H : Finset (Finset (Fin n)) // IsBinaryHierarchy Finset.univ H}),
    S₁.card = r → S₂.card = r → S₁ ≠ S₂ →
    ∃ K : Finset (Fin n), (K.card : ℕ∞) ≤ k ∧
      S₁.map (fun H => restrictClusters K H.val) ≠
        S₂.map (fun H => restrictClusters K H.val)}

/-- `D(r)`: the least `k ∈ ℕ ∪ {∞}` such that for every `n` and every two distinct multisets of
`r` unrooted binary phylogenetic trees on the taxa `{1, …, n}`, trees being compared up to
label-preserving isomorphism (through their displayed quartets), some set `K` of at most `k`
taxa tells them apart: restricting every tree to `K` gives different multisets. It is `∞` when
no finite bound exists (Sullivant, Definition 1). -/
noncomputable def disentanglingNumber (r : ℕ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∀ (n : ℕ) (S₁ S₂ : Multiset (UnrootedBinaryTree (Fin n))),
    S₁.card = r → S₂.card = r →
    S₁.map (fun T => unrootedRestriction T Finset.univ) ≠
      S₂.map (fun T => unrootedRestriction T Finset.univ) →
    ∃ K : Finset (Fin n), (K.card : ℕ∞) ≤ k ∧
      S₁.map (fun T => unrootedRestriction T K) ≠
        S₂.map (fun T => unrootedRestriction T K)}

/-- **Logarithmic disentangling bound.** For a positive number `r` of mixture components,
`RD(r) = 3 (⌊log₂ r⌋ + 1)` and `D(r) ≤ RD(r) + 1`; together with Humphries's lower bound,
`3 (⌊log₂ r⌋ + 1) ≤ D(r) ≤ 3 (⌊log₂ r⌋ + 1) + 1`.
The hypothesis `hr` restricts to positive mixture sizes, where the logarithm is defined.

Source: Seth Sullivant, "The disentangling number for phylogenetic mixtures", arXiv (2011),
Theorem 2, Proposition 3 and Theorem 4, with Humphries's lower bound as printed in the
introduction, https://doi.org/10.48550/arXiv.1107.2880.
Published in SIAM Journal on Discrete Mathematics 26(2) (2012), 856–859,
https://doi.org/10.1137/110843459; theorem locators refer to the arXiv version. -/
theorem_wanted logarithmic_disentangling_bound (r : ℕ) (hr : 0 < r) :
    rootedDisentanglingNumber r = (3 * (Nat.log 2 r + 1) : ℕ) ∧
    disentanglingNumber r ≤ rootedDisentanglingNumber r + 1 ∧
    (3 * (Nat.log 2 r + 1) : ℕ) ≤ disentanglingNumber r ∧
    disentanglingNumber r ≤ (3 * (Nat.log 2 r + 1) : ℕ) + 1

end WantedExt.Biology.LogarithmicDisentanglingBoundWanted
