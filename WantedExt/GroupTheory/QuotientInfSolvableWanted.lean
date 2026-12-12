/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Solvable

@[expose] public section

namespace MathlibExt.GroupTheory.QuotientInfSolvableWanted

/-- **Solvability of the quotient by an intersection of normal subgroups.** Let $G$ be a group
and let $H$ and $K$ be normal subgroups of $G$. If $G/H$ and $G/K$ are solvable, then
$G/(H \cap K)$ is solvable.

Source: K. Conrad, *Subgroup series I*, PDF generated 18 June 2025,
Corollary 5.13(1), p. 17; see also Corollary 5.9 and Remark 5.10, p. 16:
https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf. -/
public theorem_wanted isSolvable_quotient_inf (G : Type*) [Group G]
    (H K : Subgroup G) [H.Normal] [K.Normal]
    [Group.IsSolvable (G ⧸ H)] [Group.IsSolvable (G ⧸ K)] :
    Group.IsSolvable (G ⧸ (H ⊓ K))

end MathlibExt.GroupTheory.QuotientInfSolvableWanted
