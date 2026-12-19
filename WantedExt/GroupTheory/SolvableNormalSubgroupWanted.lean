/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Solvable

namespace MathlibExt.GroupTheory.SolvableNormalSubgroupWanted

/-- **Nontrivial normal subgroups of solvable groups contain nontrivial abelian normal subgroups.**
Let `G` be a nontrivial solvable group. Every nontrivial normal subgroup `N` of `G` contains a
nontrivial abelian subgroup `A` that is normal in `G`.

Source: K. Conrad, *Subgroup series I*, author's PDF generated 18 June 2025,
Theorem 5.19, p. 19, https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf.
-/
public theorem_wanted exists_nontrivial_abelian_normal_subgroup
    (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    ∃ A : Subgroup G, A ≤ N ∧ A ≠ ⊥ ∧ IsMulCommutative A ∧ A.Normal

end MathlibExt.GroupTheory.SolvableNormalSubgroupWanted
