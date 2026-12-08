/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.CommunityDistanceWanted

open scoped BigOperators

/-- Leaves of a tree oriented away from `root`; a singleton tree's root is a leaf. -/
noncomputable def tips {V : Type*} [Fintype V] (T : SimpleGraph V) (root : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => if v = root then T.degree v = 0 else T.degree v = 1

/-- Sum of the edge weights along the unique simple path, with zero cost on the diagonal. -/
noncomputable def cost {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (w : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical
  exact if u = v then 0 else (((hT.existsUnique_path u v).exists.choose).edges.map w).sum

/-- Community distance for two nonempty sets of tips of a finite rooted tree with strictly
positive edge weights is the mean path cost over all ordered cross-sample pairs. Samples may
have different sizes and may overlap; shared-tip diagonal pairs contribute zero. The returned
real value is constrained by the defining normalized double sum.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
diversity", PLoS ONE 11(4) (2016), e0151167, "The Community Distance", p. 4, unnumbered display,
https://doi.org/10.1371/journal.pone.0151167. -/
public def_wanted communityDistance {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) (S A B : Finset V) (hS : S = tips T root)
    (hA : A ⊆ S) (hB : B ⊆ S) (hA_nonempty : A.Nonempty) (hB_nonempty : B.Nonempty)
    (a b : ℕ) (ha : A.card = a) (hb : B.card = b) :
    {cd : ℝ // cd = (∑ u ∈ A, ∑ v ∈ B, cost T hT w u v) / ((a : ℝ) * (b : ℝ))}

end WantedExt.Biology.CommunityDistanceWanted
