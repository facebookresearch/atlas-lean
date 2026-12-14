/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.SackinIndexWanted
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace WantedExt.Biology.SackinMinimalLeafDepthsWanted

open WantedExt.Biology.SackinIndexWanted

/-- **Leaf depths of binary trees with minimal Sackin index.** Let `n ≥ 1`, `k = ⌈log₂ n⌉`
(`Nat.clog 2 n`) and `T` a binary tree with `n` leaves (every vertex has zero or two children).
Then the Sackin index of `T`, the sum `∑ x ∈ leaves T, depth T x` of its leaf depths as
`sackinIndex` specifies, is minimal among binary trees with `n` leaves if and only if either
`n = 2^k` and every leaf of `T` has depth `k`, or `n < 2^k` and the leaves of `T` have exactly
the two depths `k - 1` and `k`.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 3.1, Theorem 2,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted sackinIndex_binary_minimal_iff_leafDepths (n : ℕ) (hn : 1 ≤ n)
    (T : RootedTreeRep)
    (hT : ∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2)
    (hleaves : (leaves T).card = n) :
    (∀ U : RootedTreeRep,
        (∀ v, (children U.graph U.root v).card = 0 ∨ (children U.graph U.root v).card = 2) →
        (leaves U).card = n → ∑ x ∈ leaves T, depth T x ≤ ∑ x ∈ leaves U, depth U x) ↔
      ((n = 2 ^ Nat.clog 2 n ∧ ∀ x ∈ leaves T, depth T x = Nat.clog 2 n) ∨
        (n < 2 ^ Nat.clog 2 n ∧
          (leaves T).image (depth T) = {Nat.clog 2 n - 1, Nat.clog 2 n}))

end WantedExt.Biology.SackinMinimalLeafDepthsWanted
