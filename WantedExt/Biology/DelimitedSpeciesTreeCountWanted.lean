/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-! # Number of delimited species trees -/

@[expose] public section

namespace WantedExt.Biology.DelimitedSpeciesTreeCountWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators Nat

/-- A partition of the samples into nonempty, unordered species blocks, together with a
rooted binary tree whose leaves are labelled bijectively by those blocks. -/
def DelimitedSpeciesTree {α : Type*} [DecidableEq α] (X : Finset α) : Type _ :=
  Σ P : Finpartition X, RootedBinaryTree P.parts

/-- **Delimited species trees on `n ≥ 1` samples are counted by a Stirling sum.**
On a nonempty finite set of `n` labelled samples, the number of delimited species trees is
`∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k * (2 * k - 3)‼`; for one block, natural
subtraction makes the factor `0‼ = 1`, the convention `(-1)!! = 1`. Moreover, the partitions
of the samples into two unordered nonempty species number `Nat.stirlingSecond n 2`, and
`Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1`.

Source: B. C. O'Meara, "New heuristic methods for joint species delimitation and species tree
inference", Systematic Biology 59 (2010), 59–73, https://doi.org/10.1093/sysbio/syp077,
section "Computational Complexity of the Problem", equation (2), stated there for `n ≥ 2`
samples; the source gives the two-species split count only for 25 samples, not the closed
form `2 ^ (n - 1) - 1`. -/
public theorem_wanted nat_card_delimitedSpeciesTree {α : Type*} [DecidableEq α]
    (X : Finset α) (hX : X.Nonempty) :
    (Nat.card (DelimitedSpeciesTree X) =
      ∑ k ∈ Finset.Icc 1 X.card, Nat.stirlingSecond X.card k * (2 * k - 3)‼) ∧
    (Nat.card {P : Finpartition X // P.parts.card = 2} = Nat.stirlingSecond X.card 2) ∧
    (Nat.stirlingSecond X.card 2 = 2 ^ (X.card - 1) - 1)

end WantedExt.Biology.DelimitedSpeciesTreeCountWanted
