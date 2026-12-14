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

namespace WantedExt.Biology.SackinStarMinimumWanted

open WantedExt.Biology.SackinIndexWanted

/-- **The star uniquely minimizes the Sackin index.** For `n ≥ 2`, the least Sackin index of a
rooted tree with `n` leaves (every vertex that is not a leaf having at least two children) is
`n`, the Sackin index of a representative `T` being the sum `∑ x ∈ leaves T, depth T x` of its
leaf depths, as `sackinIndex` specifies. A tree with `n` leaves has Sackin index `n` exactly
when every leaf is a child of the root, that is, when it is the star, and any two trees with
`n` leaves and Sackin index `n` are isomorphic as rooted trees.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 2 (the star) and Section 4.1, Theorem 5,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted star_uniquely_minimizes_sackinIndex (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {S : ℕ | ∃ T : RootedTreeRep, (leaves T).card = n ∧
      S = ∑ x ∈ leaves T, depth T x} n ∧
    (∀ T : RootedTreeRep, (leaves T).card = n →
      (∑ x ∈ leaves T, depth T x = n ↔ ∀ x ∈ leaves T, depth T x = 1)) ∧
    ∀ T U : RootedTreeRep, (leaves T).card = n → (leaves U).card = n →
      ∑ x ∈ leaves T, depth T x = n →
      ∑ x ∈ leaves U, depth U x = n → Isomorphic T U

end WantedExt.Biology.SackinStarMinimumWanted
