/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyRankingWanted

open scoped BigOperators

/-- A rooted binary phylogenetic tree with leaf labels `X` and real branch lengths:
`node a l b r` has left subtree `l` on a branch of length `a` and right subtree `r`
on a branch of length `b`. Binary by construction. -/
inductive RootedTree (X : Type*) where
  | leaf : X → RootedTree X
  | node : ℝ → RootedTree X → ℝ → RootedTree X → RootedTree X

/-- Number of leaves counting multiplicity. -/
def numLeaves (X : Type*) : RootedTree X → ℕ
  | .leaf _ => 1
  | .node _ l _ r => numLeaves X l + numLeaves X r

/-- The leaf labels of the tree. -/
def leaves (X : Type*) [DecidableEq X] : RootedTree X → Finset X
  | .leaf a => {a}
  | .node _ l _ r => leaves X l ∪ leaves X r

/-- Every branch length is nonnegative. -/
def LengthsNonneg (X : Type*) : RootedTree X → Prop
  | .leaf _ => True
  | .node a l b r => 0 ≤ a ∧ 0 ≤ b ∧ LengthsNonneg X l ∧ LengthsNonneg X r

/-- Root-to-leaf distance: sum of branch lengths on the path from the root to `x`,
or `0` if `x` is not a leaf of the tree. -/
def rootDist (X : Type*) [DecidableEq X] : RootedTree X → X → ℝ
  | .leaf _, _ => 0
  | .node a l b r, x =>
    if x ∈ leaves X l then a + rootDist X l x
    else if x ∈ leaves X r then b + rootDist X r x else 0

/-- The tree is ultrametric: all leaves are at the same distance from the root. -/
def IsUltrametric (X : Type*) [DecidableEq X] (T : RootedTree X) : Prop :=
  ∃ h : ℝ, ∀ x ∈ leaves X T, rootDist X T x = h

/-- Every taxon in `X` labels exactly one leaf. -/
def WellFormed (X : Type*) [Fintype X] [DecidableEq X] (T : RootedTree X) : Prop :=
  leaves X T = Finset.univ ∧ numLeaves X T = Fintype.card X

/-- Rooted phylogenetic diversity: total length of the smallest subtree containing
`S` and the root. An edge contributes its length iff its clade meets `S`. -/
noncomputable def rootedPD (X : Type*) [DecidableEq X] : RootedTree X → Finset X → ℝ
  | .leaf _, _ => 0
  | .node a l b r, S =>
    (if leaves X l ∩ S = ∅ then 0 else a + rootedPD X l (S ∩ leaves X l)) +
    (if leaves X r ∩ S = ∅ then 0 else b + rootedPD X r (S ∩ leaves X r))

/-- Original Shapley value of taxon `a`: `1/n!` times the sum over all coalitions
`S ∋ a` of `(|S|-1)! (n-|S|)! (PD(S) - PD(S ∖ {a}))`. -/
noncomputable def shapleyValue (X : Type*) [Fintype X] [DecidableEq X]
    (T : RootedTree X) (a : X) : ℝ :=
  let n := Fintype.card X
  (1 / (Nat.factorial n : ℝ)) * ∑ S ∈ (Finset.powerset Finset.univ).filter (fun S => a ∈ S),
    (Nat.factorial (S.card - 1) : ℝ) * (Nat.factorial (n - S.card) : ℝ) *
      (rootedPD X T S - rootedPD X T (S.erase a))

/-- Modified Shapley value of taxon `a`: the same sum restricted to coalitions
with `|S| ≥ 2`. -/
noncomputable def modifiedShapleyValue (X : Type*) [Fintype X] [DecidableEq X]
    (T : RootedTree X) (a : X) : ℝ :=
  let n := Fintype.card X
  (1 / (Nat.factorial n : ℝ)) *
    ∑ S ∈ (Finset.powerset Finset.univ).filter (fun S => a ∈ S ∧ 2 ≤ S.card),
      (Nat.factorial (S.card - 1) : ℝ) * (Nat.factorial (n - S.card) : ℝ) *
        (rootedPD X T S - rootedPD X T (S.erase a))

/-- **Rankings from versions of the phylogenetic Shapley value agree on ultrametric
trees**: if `T` is a rooted binary ultrametric tree over taxa `X` with nonnegative
branch lengths, then the rankings induced by the original Shapley value and by the
modified Shapley value are identical: for all taxa `a` and `b`, `a` precedes `b`
under one index iff it does under the other.

Source: K. Wicke and M. Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value",
arXiv:1507.08620 (2015), Proposition 1. Published version: Journal of Theoretical
Biology 430 (2017), 207-214, https://doi.org/10.1016/j.jtbi.2017.07.010. -/
public theorem_wanted shapley_ranking_eq_modified_of_ultrametric (X : Type*)
    [Fintype X] [DecidableEq X] (T : RootedTree X)
    (hW : WellFormed X T) (hL : LengthsNonneg X T) (hU : IsUltrametric X T) :
    ∀ a b : X, shapleyValue X T a ≤ shapleyValue X T b ↔
      modifiedShapleyValue X T a ≤ modifiedShapleyValue X T b

end WantedExt.Biology.PhylogeneticShapleyRankingWanted
