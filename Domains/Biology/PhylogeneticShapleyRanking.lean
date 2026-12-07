/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Tree.WeightedLeafDistance
public import MathlibExt.GameTheory.ShapleyValueFormula

/-! # Rankings from versions of the phylogenetic Shapley value agree on ultrametric trees

On a well-formed rooted binary ultrametric tree, where each taxon labels exactly one
leaf, the rankings induced by the original phylogenetic Shapley value and by the modified
Shapley value coincide (`shapley_ranking_eq_modified_of_ultrametric`): the two values differ
by the singleton-coalition term `shapleyWeight n 1 * h`, which is the same for every taxon
since all root-to-leaf distances equal `h`. Supporting definitions: leaf counting and
labels (`numLeaves`, `leaves`),
branch-length nonnegativity (`LengthsNonneg`), root-to-leaf distance (`rootDist`), the
ultrametric and well-formedness predicates (`IsUltrametric`, `WellFormed`), rooted
phylogenetic diversity (`rootedPD`), the phylogenetic-diversity game (`pdGame`) and the
modified Shapley value (`modifiedShapleyValue`).

## References

* K. Wicke and M. Fischer, "Comparing the rankings obtained from two biodiversity indices:
  the Fair Proportion Index and the Shapley Value", Journal of Theoretical Biology 430
  (2017), 207-214, https://doi.org/10.1016/j.jtbi.2017.07.010; numbering as in
  arXiv:1507.08620v4 (2017): Definitions 1, 3 and 4 and Proposition 1,
  https://arxiv.org/abs/1507.08620v4.
-/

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

/-- The leaf labels are at most the leaves counted with multiplicity. -/
private theorem card_leaves_le_numLeaves (X : Type*) [DecidableEq X] (T : RTree X) :
    (leaves X T).card ≤ numLeaves X T := by
  induction T with
  | leaf _ => simp [leaves, numLeaves]
  | node _ l _ r ihl ihr =>
    simp only [leaves, numLeaves]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihl ihr)

/-- On a tree whose labels are distinct, rooted phylogenetic diversity of a singleton is the
root-to-leaf distance. -/
private theorem rootedPD_singleton_eq_rootDist (X : Type*) [DecidableEq X] (T : RTree X) :
    (leaves X T).card = numLeaves X T → ∀ x : X, rootedPD X T {x} = rootDist X T x := by
  induction T with
  | leaf _ => intro _ _; rfl
  | node a l b r ihl ihr =>
    intro hcard x
    simp only [leaves, numLeaves] at hcard
    have h1 := card_leaves_le_numLeaves X l
    have h2 := card_leaves_le_numLeaves X r
    have hunion := Finset.card_union_add_card_inter (leaves X l) (leaves X r)
    have hinter : (leaves X l ∩ leaves X r).card = 0 := by omega
    have hcl : (leaves X l).card = numLeaves X l := by omega
    have hcr : (leaves X r).card = numLeaves X r := by omega
    have hdisj : Disjoint (leaves X l) (leaves X r) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp hinter
    have hempty : ∀ s : Finset X, x ∉ s → s ∩ {x} = ∅ := by
      intro s hx
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_inter, Finset.mem_singleton] at hy
      exact hx (hy.2 ▸ hy.1)
    by_cases hl : x ∈ leaves X l <;> by_cases hr : x ∈ leaves X r
    · exact absurd hr (Finset.disjoint_left.mp hdisj hl)
    · have e1 : leaves X l ∩ {x} ≠ ∅ :=
        Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨hl, Finset.mem_singleton_self x⟩)
      have e3 : {x} ∩ leaves X l = {x} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hl)
      have hPD : rootedPD X (RTree.node a l b r) {x} = (a + rootedPD X l {x}) + 0 := by
        simp only [rootedPD, ite_eq_right e1, ite_eq_left (hempty _ hr), e3]
      have hRD : rootDist X (RTree.node a l b r) x = a + rootDist X l x := by
        simp only [rootDist, ite_eq_left hl]
      rw [hPD, hRD, ihl hcl x, add_zero]
    · have e2 : leaves X r ∩ {x} ≠ ∅ :=
        Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨hr, Finset.mem_singleton_self x⟩)
      have e3 : {x} ∩ leaves X r = {x} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hr)
      have hPD : rootedPD X (RTree.node a l b r) {x} = 0 + (b + rootedPD X r {x}) := by
        simp only [rootedPD, ite_eq_left (hempty _ hl), ite_eq_right e2, e3]
      have hRD : rootDist X (RTree.node a l b r) x = b + rootDist X r x := by
        simp only [rootDist, ite_eq_right hl, ite_eq_left hr]
      rw [hPD, hRD, ihr hcr x, zero_add]
    · have hPD : rootedPD X (RTree.node a l b r) {x} = 0 + 0 := by
        simp only [rootedPD, ite_eq_left (hempty _ hl), ite_eq_left (hempty _ hr)]
      have hRD : rootDist X (RTree.node a l b r) x = 0 := by
        simp only [rootDist, ite_eq_right hl, ite_eq_right hr]
      rw [hPD, hRD, add_zero]

/-- The worth of a finite coalition in the phylogenetic-diversity game is its rooted
phylogenetic diversity. -/
private theorem pdGame_charFun_coe (X : Type*) [Fintype X] [DecidableEq X] (T : RTree X)
    (S : Finset X) : (pdGame X T).charFun ↑S = rootedPD X T S := by
  have h : (Set.toFinite (↑S : Set X)).toFinset = S :=
    Finset.coe_injective (Set.Finite.coe_toFinset _)
  exact congrArg (rootedPD X T) h

/-- The coalitions containing `a` with fewer than two taxa are just `{a}`. -/
private theorem filter_singleton_compl (X : Type*) [Fintype X] [DecidableEq X] (a : X) :
    (Finset.univ.filter (fun S : Finset X => a ∈ S)).filter (fun S => ¬ 2 ≤ S.card) = {{a}} := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨haS, hcard⟩
    have h1 : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, haS⟩
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
    subst hb
    rw [Finset.mem_singleton] at haS
    subst haS
    rfl
  · rintro rfl
    refine ⟨Finset.mem_singleton_self a, ?_⟩
    rw [Finset.card_singleton]
    decide

/-- On a well-formed tree, where each taxon labels exactly one leaf and all root-to-leaf
distances equal `h`, the original Shapley value equals the modified one plus the
singleton-coalition term `shapleyWeight n 1 * h`, which is the same for every taxon. -/
private theorem shapley_eq_modified_add_const (X : Type*) [Fintype X] [DecidableEq X]
    (T : RTree X) (hW : WellFormed X T) (h : ℝ)
    (hh : ∀ x ∈ leaves X T, rootDist X T x = h) (a : X) :
    shapleyFormula (pdGame X T) a =
      modifiedShapleyValue X T a + shapleyWeight (Fintype.card X) 1 * h := by
  obtain ⟨hLeaves, hNum⟩ := hW
  have hcard : (leaves X T).card = numLeaves X T := by
    rw [hLeaves, hNum, Finset.card_univ]
  have ha_mem : a ∈ leaves X T := by
    rw [hLeaves]
    exact Finset.mem_univ a
  have hPD1 : (pdGame X T).charFun ↑({a} : Finset X) = h := by
    rw [pdGame_charFun_coe, rootedPD_singleton_eq_rootDist X T hcard a, hh a ha_mem]
  have hPD0 : (pdGame X T).charFun ↑(({a} : Finset X).erase a) = 0 := by
    rw [Finset.erase_singleton, Finset.coe_empty, (pdGame X T).empty]
  have hmod : (Finset.univ.filter (fun S : Finset X => a ∈ S)).filter (fun S => 2 ≤ S.card) =
      Finset.univ.filter (fun S : Finset X => a ∈ S ∧ 2 ≤ S.card) :=
    Finset.filter_filter _ _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun S : Finset X => a ∈ S)) (fun S : Finset X => 2 ≤ S.card)
    (fun S : Finset X => shapleyWeight (Fintype.card X) S.card *
      ((pdGame X T).charFun ↑S - (pdGame X T).charFun ↑(S.erase a)))
  simp only [hmod, filter_singleton_compl X a, Finset.sum_singleton, Finset.card_singleton,
    hPD1, hPD0, sub_zero] at hsplit
  rw [MathlibExt.GameTheory.ShapleyValue.shapleyFormula_apply]
  exact hsplit.symm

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
public theorem shapley_ranking_eq_modified_of_ultrametric (X : Type*)
    [Fintype X] [DecidableEq X] (T : RTree X)
    (hW : WellFormed X T) (hL : LengthsNonneg X T) (hU : IsUltrametric X T) :
    ∀ a b : X, shapleyFormula (pdGame X T) a ≤ shapleyFormula (pdGame X T) b ↔
      modifiedShapleyValue X T a ≤ modifiedShapleyValue X T b
    := by
  have _ : LengthsNonneg X T := hL
  obtain ⟨h, hh⟩ := hU
  intro a b
  rw [shapley_eq_modified_add_const X T hW h hh a,
    shapley_eq_modified_add_const X T hW h hh b]
  exact add_le_add_iff_right _

end WantedExt.Biology.PhylogeneticShapleyRankingWanted
