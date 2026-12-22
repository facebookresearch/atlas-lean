/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.SackinIndexWanted

@[expose] public section

namespace WantedExt.Biology.SackinCaterpillarMaximumWanted

open WantedExt.Biology.SackinIndexWanted

/-- **The caterpillar uniquely maximizes the Sackin index.** For `n ≥ 1`, the greatest Sackin
index of a rooted tree with `n` leaves (every vertex that is not a leaf having at least two
children, binary or not) is `n (n + 1) / 2 - 1`, the Sackin index of a representative `T` being
the sum `∑ x ∈ leaves T, depth T x` of its leaf depths, as `sackinIndex` specifies. Any two trees
with `n` leaves and this Sackin index are isomorphic as rooted trees, and for `n ≥ 2` a tree with
`n` leaves has this Sackin index exactly when it is the caterpillar: it is binary (every vertex
has zero or two children) and has exactly one cherry (a vertex whose two children are leaves).

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, https://doi.org/10.1007/s00026-021-00539-2
(also arXiv:1801.10418v6). -/
public theorem_wanted caterpillar_uniquely_maximizes_sackinIndex (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {S : ℕ | ∃ T : RootedTreeRep, (leaves T).card = n ∧
      S = ∑ x ∈ leaves T, depth T x} (n * (n + 1) / 2 - 1) ∧
    (∀ T U : RootedTreeRep, (leaves T).card = n → (leaves U).card = n →
      ∑ x ∈ leaves T, depth T x = n * (n + 1) / 2 - 1 →
      ∑ x ∈ leaves U, depth U x = n * (n + 1) / 2 - 1 → Isomorphic T U) ∧
    (2 ≤ n → ∀ T : RootedTreeRep, (leaves T).card = n →
      (∑ x ∈ leaves T, depth T x = n * (n + 1) / 2 - 1 ↔
        (∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2) ∧
        (Finset.univ.filter fun v => (children T.graph T.root v).card = 2 ∧
          children T.graph T.root v ⊆ leaves T).card = 1))

end WantedExt.Biology.SackinCaterpillarMaximumWanted
