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

namespace WantedExt.Biology.SackinBinaryMinimumWanted

open WantedExt.Biology.SackinIndexWanted

/-- **Minimum Sackin index of a binary tree.** For `n ≥ 1` and `k = ⌈log₂ n⌉` (`Nat.clog 2 n`),
the least Sackin index of a binary tree with `n` leaves (every vertex has zero or two children)
is `n (k + 1) - 2^k`, the Sackin index of a representative `T` being the sum
`∑ x ∈ leaves T, depth T x` of its leaf depths, as `sackinIndex` specifies. When `n = 2^k` this
equals `k 2^k`.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 3.1, Theorem 2,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted sackinIndex_binary_minimum (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {S : ℕ | ∃ T : RootedTreeRep,
      (∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2) ∧
      (leaves T).card = n ∧ S = ∑ x ∈ leaves T, depth T x}
      (n * (Nat.clog 2 n + 1) - 2 ^ Nat.clog 2 n) ∧
    (n = 2 ^ Nat.clog 2 n →
      n * (Nat.clog 2 n + 1) - 2 ^ Nat.clog 2 n = Nat.clog 2 n * 2 ^ Nat.clog 2 n)

end WantedExt.Biology.SackinBinaryMinimumWanted
