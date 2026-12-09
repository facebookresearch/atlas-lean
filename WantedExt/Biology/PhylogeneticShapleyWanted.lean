/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.GameTheory.ShapleyValueFormula

/-! # The rooted phylogenetic Shapley value equals Fair Proportion -/

@[expose] public section

namespace WantedExt.Biology.PhylogeneticShapleyWanted

open MathlibExt.GameTheory.ShapleyValue
open scoped BigOperators

/-- Taxa below a vertex, including a taxon labelling the vertex itself. -/
noncomputable def descendantTaxa {V X : Type*} [Fintype X]
    (G : Digraph V) (label : X → V) (v : V) : Finset X := by
  classical
  exact Finset.univ.filter (fun a => Relation.ReflTransGen G.Adj v (label a))

/-- **Rooted phylogenetic diversity of a labelled digraph.** The sum of `length u w`
over the edges `u → w` of `G` whose child endpoint `w` has some taxon of `S` among
its descendant taxa. -/
noncomputable def rootedPD {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (S : Set X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ ∃ a ∈ S, a ∈ descendantTaxa G label e.2),
    length e.1 e.2

/-- The normalized cooperative game with rooted phylogenetic diversity as its worth. -/
noncomputable def rootedPDGame {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) : CoopGame X where
  charFun := rootedPD G label length
  empty := by classical simp [rootedPD]

/-- Fair Proportion: each edge on the root-to-taxon path contributes its length
divided by the number of descendant leaves of its child endpoint. -/
noncomputable def fairProportion {V X : Type*} [Fintype V] [Fintype X]
    (G : Digraph V) (label : X → V) (length : V → V → ℝ) (a : X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G label e.2),
    length e.1 e.2 / ((descendantTaxa G label e.2).card : ℝ)

/-- For every taxon of a finite rooted phylogenetic tree with nonnegative real edge
lengths, the original Shapley value of the rooted phylogenetic-diversity game equals
its Fair Proportion index. `label` bijectively labels all leaves (the sinks of the
root-oriented tree); `hT` gives a unique root-to-vertex path. Arbitrary branching is
allowed, including unary vertices and the one-vertex tree. Thus no binary restriction
is imposed. A contributing edge has at least the taxon `a` below it, so its descendant
count is positive. Wicke and Fischer take all edge lengths positive (their Section 2);
zero lengths are allowed here.

Here `n = Fintype.card X`. The imported `shapleyFormula` sums over all coalitions
`S` containing `a`, including singletons, with coefficient
`(|S| - 1)! * (n - |S|)! / n!` and marginal contribution
`rootedPD S - rootedPD (S.erase a)`. The root is included in every connecting subtree,
and the empty coalition has diversity zero.

Sources: M. Fuchs and E. Y. Jin, "Equality of Shapley value and fair proportion index
in phylogenetic trees", Journal of Mathematical Biology 71 (2015), 1133–1147;
K. Wicke and M. Fischer, "Comparing the rankings obtained from two biodiversity
indices: the Fair Proportion Index and the Shapley Value", Journal of Theoretical
Biology 430 (2017), 207–214, https://doi.org/10.1016/j.jtbi.2017.07.010;
Definitions 2–3 and Theorem 1 of https://arxiv.org/abs/1507.08620v4. -/
public theorem_wanted shapleyValue_eq_fairProportion
    (V X : Type*) [Fintype V] [Fintype X] [DecidableEq X]
    (G : Digraph V) [DecidableRel G.Adj] (root : V)
    (hT : G.IsRootedTree root) (label : X ≃ ↥G.leaves)
    (length : V → V → ℝ) (hLength : ∀ u v, G.Adj u v → 0 ≤ length u v) :
    ∀ a : X,
      shapleyFormula (rootedPDGame G (fun x => (label x).val) length) a =
        fairProportion G (fun x => (label x).val) length a

end WantedExt.Biology.PhylogeneticShapleyWanted
