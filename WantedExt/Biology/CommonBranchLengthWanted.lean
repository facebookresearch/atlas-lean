/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Common branch length -/

@[expose] public section

namespace WantedExt.Biology.CommonBranchLengthWanted

/-- The edges of the smallest subtree containing `R`: a sampled tip lies below the
child endpoint and another sampled tip lies outside that subtree. -/
noncomputable def sampleEdges {V : Type*} [Fintype V] (T : Digraph V)
    (R : Finset V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => T.Adj e.1 e.2 ∧
    (∃ x ∈ R, Relation.ReflTransGen T.Adj e.2 x) ∧
    (∃ x ∈ R, ¬ Relation.ReflTransGen T.Adj e.2 x)

/-- **Common branch length** of nonempty tip samples `A` and `B` in a finite rooted
tree with positive real edge weights: the total weight of the edges shared by their
smallest spanning subtrees. The tip set is `T.leaves`; a tip lies below an edge when
it is reachable from its child endpoint, including that endpoint itself. Singleton
samples are allowed and have no spanning edges. This is a similarity measure,
related to PhyloSor and UniFrac.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic
beta diversity", PLoS ONE 11(4) (2016), e0151167, "The Common Branch Length", Eq. (8)
(p. 7), the proof of Theorem 4 (p. 8), and "Computing the value of CBL for a given pair
of samples" (p. 11). https://doi.org/10.1371/journal.pone.0151167 -/
public def_wanted commonBranchLength {V : Type*} [Fintype V] [DecidableEq V]
    (T : Digraph V) [DecidableRel T.Adj] (root : V) (hT : T.IsRootedTree root)
    (w : V × V → ℝ) (hw : ∀ u v, T.Adj u v → 0 < w (u, v))
    (A B : Finset V) (hA : A ⊆ T.leaves) (hB : B ⊆ T.leaves)
    (hA_nonempty : A.Nonempty) (hB_nonempty : B.Nonempty) :
    {c : ℝ // c = ∑ e ∈ sampleEdges T A ∩ sampleEdges T B, w e}

end WantedExt.Biology.CommonBranchLengthWanted
