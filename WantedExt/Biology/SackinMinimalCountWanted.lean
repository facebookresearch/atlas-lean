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
public import Mathlib.Data.Set.Card

@[expose] public section

namespace WantedExt.Biology.SackinMinimalCountWanted

open WantedExt.Biology.SackinIndexWanted

/-- The number `s(n)` of binary rooted trees with `n` leaves (every vertex having zero or two
children), counted up to root-preserving isomorphism, whose Sackin index is minimal among binary
trees with `n` leaves; the Sackin index of a representative `T` is the sum
`∑ x ∈ leaves T, depth T x` of its leaf depths, as `sackinIndex` specifies. -/
noncomputable def sackinMinimalCount (n : ℕ) : ℕ :=
  Set.ncard {t : RootedTree | ∃ T : RootedTreeRep, Quotient.mk rootedTreeSetoid T = t ∧
    (∀ v, (children T.graph T.root v).card = 0 ∨ (children T.graph T.root v).card = 2) ∧
    (leaves T).card = n ∧
    ∀ U : RootedTreeRep,
      (∀ v, (children U.graph U.root v).card = 0 ∨ (children U.graph U.root v).card = 2) →
      (leaves U).card = n → ∑ x ∈ leaves T, depth T x ≤ ∑ x ∈ leaves U, depth U x}

/-- **Number of binary tree shapes with minimal Sackin index.** Let `s(n)` be
`sackinMinimalCount n` and `k = ⌈log₂ n⌉` (`Nat.clog 2 n`). Then `s(1) = 1`, and for `n ≥ 2`,
`s(n)` is the sum of `s(n_a) s(n_b)` over the pairs of positive integers with `n_a + n_b = n`,
`n/2 < n_a ≤ 2^(k-1)` and `n_b ≥ 2^(k-2)`, plus `f(n)`, where `f(n) = 0` for odd `n` and
`f(n) = (s(n/2) + 1).choose 2` for even `n`.

Source: M. Fischer, "Extremal values of the Sackin tree balance index", Annals of
Combinatorics 25 (2021), 515–541, Section 3.1, Theorem 3,
https://doi.org/10.1007/s00026-021-00539-2 (also arXiv:1801.10418v6). -/
public theorem_wanted sackinMinimalCount_recursion :
    sackinMinimalCount 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
      sackinMinimalCount n =
        (∑ a ∈ Finset.Icc 1 (n - 1),
          if n < 2 * a ∧ a ≤ 2 ^ (Nat.clog 2 n - 1) ∧ 2 ^ (Nat.clog 2 n - 2) ≤ n - a then
            sackinMinimalCount a * sackinMinimalCount (n - a)
          else 0) +
        if Even n then (sackinMinimalCount (n / 2) + 1).choose 2 else 0

end WantedExt.Biology.SackinMinimalCountWanted
