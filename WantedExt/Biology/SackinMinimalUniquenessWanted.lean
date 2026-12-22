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

namespace WantedExt.Biology.SackinMinimalUniquenessWanted

open WantedExt.Biology.SackinIndexWanted

/-- **When the binary tree with minimal Sackin index is unique.** For `n ≥ 1`, exactly one binary
rooted tree with `n` leaves (every vertex having zero or two children), up to root-preserving
isomorphism, has minimal Sackin index among binary trees with `n` leaves if and only if
`n ∈ {2^m - 1, 2^m, 2^m + 1}` for some integer `m ≥ 1`. The Sackin index of a representative
`T` is the sum `∑ x ∈ leaves T, depth T x` of its leaf depths, as `sackinIndex` specifies.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 3.1, Corollary 1,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted sackinMinimal_binary_unique_iff (n : ℕ) (hn : 1 ≤ n) :
    ((∃ T : RootedTreeRep,
        (∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2) ∧
        (leaves T).card = n ∧
        ∀ U : RootedTreeRep,
          (∀ v, (children U.graph U.root v).card = 0 ∨ (children U.graph U.root v).card = 2) →
          (leaves U).card = n → ∑ x ∈ leaves T, depth T x ≤ ∑ x ∈ leaves U, depth U x) ∧
      ∀ T U : RootedTreeRep,
        (∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2) →
        (leaves T).card = n →
        (∀ W : RootedTreeRep,
          (∀ v, (children W.graph W.root v).card = 0 ∨ (children W.graph W.root v).card = 2) →
          (leaves W).card = n → ∑ x ∈ leaves T, depth T x ≤ ∑ x ∈ leaves W, depth W x) →
        (∀ v, (children U.graph U.root v).card = 0 ∨ (children U.graph U.root v).card = 2) →
        (leaves U).card = n →
        (∀ W : RootedTreeRep,
          (∀ v, (children W.graph W.root v).card = 0 ∨ (children W.graph W.root v).card = 2) →
          (leaves W).card = n → ∑ x ∈ leaves U, depth U x ≤ ∑ x ∈ leaves W, depth W x) →
        Isomorphic T U) ↔
      ∃ m : ℕ, 1 ≤ m ∧ (n = 2 ^ m - 1 ∨ n = 2 ^ m ∨ n = 2 ^ m + 1)

end WantedExt.Biology.SackinMinimalUniquenessWanted
