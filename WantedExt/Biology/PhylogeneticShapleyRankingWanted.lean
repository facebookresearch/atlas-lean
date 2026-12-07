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
public import MathlibExt.Combinatorics.Tree.WeightedLeafDistance
public import MathlibExt.GameTheory.ShapleyValueFormula

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyRankingWanted

open scoped BigOperators

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution (RTree)
open MathlibExt.GameTheory.ShapleyValue (CoopGame shapleyFormula shapleyWeight)

/-- Number of leaves counting multiplicity. -/
def numLeaves (X : Type*) : RTree X → ℕ
  | .leaf _ => 1
  | .node _ l _ r => numLeaves X l + numLeaves X r

/-- The leaf labels of the tree. -/
def leaves (X : Type*) [DecidableEq X] : RTree X → Finset X
  | .leaf a => {a}
  | .node _ l _ r => leaves X l ∪ leaves X r

/-- Every branch length is nonnegative. -/
def LengthsNonneg (X : Type*) : RTree X → Prop
  | .leaf _ => True
  | .node a l b r => 0 ≤ a ∧ 0 ≤ b ∧ LengthsNonneg X l ∧ LengthsNonneg X r

/-- Root-to-leaf distance: sum of branch lengths on the path from the root to `x`,
or `0` if `x` is not a leaf of the tree. -/
def rootDist (X : Type*) [DecidableEq X] : RTree X → X → ℝ
  | .leaf _, _ => 0
  | .node a l b r, x =>
    if x ∈ leaves X l then a + rootDist X l x
    else if x ∈ leaves X r then b + rootDist X r x else 0

/-- The tree is ultrametric: all leaves are at the same distance from the root. -/
def IsUltrametric (X : Type*) [DecidableEq X] (T : RTree X) : Prop :=
  ∃ h : ℝ, ∀ x ∈ leaves X T, rootDist X T x = h

/-- Every taxon in `X` labels exactly one leaf. -/
def WellFormed (X : Type*) [Fintype X] [DecidableEq X] (T : RTree X) : Prop :=
  leaves X T = Finset.univ ∧ numLeaves X T = Fintype.card X

/-- Rooted phylogenetic diversity: total length of the smallest subtree containing
`S` and the root. An edge contributes its length iff its clade meets `S`. -/
noncomputable def rootedPD (X : Type*) [DecidableEq X] : RTree X → Finset X → ℝ
  | .leaf _, _ => 0
  | .node a l b r, S =>
    (if leaves X l ∩ S = ∅ then 0 else a + rootedPD X l (S ∩ leaves X l)) +
    (if leaves X r ∩ S = ∅ then 0 else b + rootedPD X r (S ∩ leaves X r))

/-- **Phylogenetic-diversity game.** The cooperative game on the taxa `X` whose worth of a
coalition `S` is its rooted phylogenetic diversity `rootedPD X T S`. -/
noncomputable def pdGame (X : Type*) [Fintype X] [DecidableEq X] (T : RTree X) : CoopGame X where
  charFun S := rootedPD X T (Set.toFinite S).toFinset
  empty := by cases T <;> simp [rootedPD]

/-- Modified Shapley value of taxon `a`: the sum in Shapley's formula for `pdGame X T`
restricted to coalitions with `|S| ≥ 2`, that is, the sum over the coalitions `S ∋ a` with
`|S| ≥ 2` of `shapleyWeight n |S| * (PD(S) - PD(S ∖ {a}))`, `n` the number of taxa. -/
noncomputable def modifiedShapleyValue (X : Type*) [Fintype X] [DecidableEq X]
    (T : RTree X) (a : X) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset X => a ∈ S ∧ 2 ≤ S.card),
    shapleyWeight (Fintype.card X) S.card *
      ((pdGame X T).charFun ↑S - (pdGame X T).charFun ↑(S.erase a))

/-- **Rankings from versions of the phylogenetic Shapley value agree on ultrametric
trees**: if `T` is a rooted binary ultrametric tree over taxa `X` with nonnegative
branch lengths, then the rankings induced by the original Shapley value (Shapley's formula
for `pdGame X T`) and by the modified Shapley value are identical: for all taxa `a` and `b`,
`a` precedes `b` under one index iff it does under the other. The source takes branch
lengths positive; zero lengths are allowed here, and the statement stays true.

Source: K. Wicke and M. Fischer, "Comparing the rankings obtained from two
biodiversity indices: the Fair Proportion Index and the Shapley Value", Journal of
Theoretical Biology 430 (2017), 207-214, https://doi.org/10.1016/j.jtbi.2017.07.010;
numbering as in arXiv:1507.08620v4 (2017): Definitions 1, 3 and 4 and Proposition 1,
https://arxiv.org/abs/1507.08620v4. -/
public theorem_wanted shapley_ranking_eq_modified_of_ultrametric (X : Type*)
    [Fintype X] [DecidableEq X] (T : RTree X)
    (hW : WellFormed X T) (hL : LengthsNonneg X T) (hU : IsUltrametric X T) :
    ∀ a b : X, shapleyFormula (pdGame X T) a ≤ shapleyFormula (pdGame X T) b ↔
      modifiedShapleyValue X T a ≤ modifiedShapleyValue X T b

end WantedExt.Biology.PhylogeneticShapleyRankingWanted
