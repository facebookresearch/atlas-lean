/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Domains.Biology.Dynamics.CumomerCascadeEdgeCounts

/-! # Isomorphic path copies in the cumomer cascade -/

@[expose] public section

namespace WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted

/-- The transported label set at pool `i` for the level copy indexed by `T`: `T` itself at the
first pool, mapped forward by each step's atom map. A cumomer is its finite set of labeled
positions; positions outside that set are wildcards. -/
def copyNode {α : Type*} (f : ℕ → α ↪ α) (T : Finset α) : ℕ → Finset α
  | 0 => T
  | n + 1 => (copyNode f T n).map (f n)

/-- The cumomer node of copy `T` at pool `i`: the pool paired with its transported label set.
The pairs keep pools distinct even when label sets coincide as bare position sets. -/
def copyVertex {α : Type*} (P : ℕ → Finset α) (f : ℕ → α ↪ α) (T : Finset α)
    (i : ℕ) : Finset α × Finset α :=
  (P i, copyNode f T i)

/-- The end-to-end carried fragment: the positions of `P 0` whose forward images stay inside
every step's transported domain `D i`. This is the largest fragment the reaction sequence
transports end to end, so its cardinality is the sequence's width. -/
def carriedFragment {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l : ℕ) : Finset α :=
  (P 0).filter fun x => ∀ i < l, copyNode f {x} i ⊆ D i

/-- The weight-conserving edges of step `i` on weight level `k` for its transported fragment:
the `unimolecularEdges` of the domain `D i` along `f i`. From the carried fragment's
perspective each step is an injective transport, so this also gives the one-fragment
components of bimolecular `assemblyEdges` and `splittingEdges` when the step belongs to an
assembly or a splitting reaction. -/
def stepEdges {α : Type*} [DecidableEq α] (D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (i k : ℕ) : Finset (Finset α × Finset α) :=
  WantedExt.Biology.CumomerCascadeEdgeCountsWanted.unimolecularEdges (D i) (f i) k

/-- The isomorphic copies of the reaction path on weight level `k`, indexed by their initial
label sets: the `k`-element subsets of `P 0` that extend to a full chain of weight-`k`
cumomer nodes linked by each step's weight-conserving edges. -/
def chainStarters {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l k : ℕ) : Finset (Finset α) :=
  ((P 0).powersetCard k).filter fun T =>
    (∀ i < l + 1, copyNode f T i ∈ (P i).powersetCard k) ∧
    (∀ i < l, (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k)

/-- All isomorphic copies across positive weight levels, indexed by initial label set: the
nonempty subsets of `P 0` chaining at their own cardinality. Weight zero is excluded, as in
the translation that removes all-wildcard nodes. -/
def allChains {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l : ℕ) : Finset (Finset α) :=
  (P 0).powerset.filter fun T =>
    T ≠ ∅ ∧
    (∀ i < l + 1, copyNode f T i ∈ (P i).powersetCard T.card) ∧
    (∀ i < l, (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i T.card)

/-- On each positive weight level `k` of the cumomer cascade, a reaction sequence of width `s`
through pairwise distinct pools induces `s.choose k` pairwise node-disjoint directed paths
isomorphic to the original reaction path, `2 ^ s - 1` in total, and no isomorphic copy on
levels above `s`. The same holds, with closed copies, when the last pool equals the first,
the other pools are distinct and every transported position returns to its own place.

Here pools are finite position sets, each step carries a transported domain by an injective
atom map into the next pool (so pools may shrink or grow through splitting and assembly
fragments), width is the cardinality of the end-to-end carried fragment, and an isomorphic
copy on level `k` is a chain of weight-`k` cumomer nodes linked by the steps'
weight-conserving edges. Weight zero is excluded, as in the translation that removes
all-wildcard nodes. The distinct-pools hypothesis and the closed-copy clause correct the
source's Lemma 3, whose copies can otherwise share nodes.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 5-7, Lemma 3 and its appendix proof. -/
theorem_wanted isomorphic_paths_on_weight_levels {α : Type*} [DecidableEq α]
    (l : ℕ) (P D : ℕ → Finset α) (f : ℕ → α ↪ α) (S : Finset α) (s : ℕ)
    (hl : 0 < l)
    (hD : ∀ i < l, D i ⊆ P i)
    (hmaps : ∀ i < l, (D i).map (f i) ⊆ P (i + 1))
    (hS : S = carriedFragment P D f l)
    (hs : S.card = s) :
    (∀ k, 0 < k → chainStarters P D f l k = S.powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i ≤ l,
      copyNode f T i ∈ (P i).powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i < l,
      (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k) ∧
    (∀ k, 0 < k → k ≤ s → (chainStarters P D f l k).card = s.choose k) ∧
    (allChains P D f l = S.powerset.erase ∅ ∧
      (allChains P D f l).card = 2 ^ s - 1) ∧
    (∀ k, s < k → chainStarters P D f l k = ∅) ∧
    ((∀ i j, i ≤ l → j ≤ l → i ≠ j → P i ≠ P j) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k, ∀ i j, i ≤ l → j ≤ l →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ s → ∀ T ∈ chainStarters P D f l k,
        ∀ U ∈ chainStarters P D f l k,
        T ≠ U → ∀ i j, i ≤ l → j ≤ l →
        copyVertex P f T i ≠ copyVertex P f U j)) ∧
    ((P l = P 0 ∧ (∀ i j, i < l → j < l → i ≠ j → P i ≠ P j) ∧
      (∀ x ∈ S, copyNode f {x} l = {x})) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k,
        copyVertex P f T l = copyVertex P f T 0) ∧
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k, ∀ i j, i < l → j < l →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ s → ∀ T ∈ chainStarters P D f l k,
        ∀ U ∈ chainStarters P D f l k,
        T ≠ U → ∀ i j, i < l → j < l →
        copyVertex P f T i ≠ copyVertex P f U j))

end WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted
