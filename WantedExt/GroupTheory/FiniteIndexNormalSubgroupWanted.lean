/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Index

namespace WantedExt.GroupTheory.FiniteIndexNormalSubgroupWanted

/-- **A subgroup of finite index contains a normal subgroup of finite index.** Let `G` be a
group and `H` a subgroup of `G` of finite index (`H.FiniteIndex`). Then `G` has a normal
subgroup `N` of `G` of finite index with `N ≤ H` (for instance the normal core
`H.normalCore`).

Source: K. Conrad, *Group actions*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/gpaction.pdf>, Theorem 6.8(i) and its
proof, p. 25; the normal-core form is Mathlib's `Subgroup.finiteIndex_normalCore`. -/
public theorem_wanted exists_normal_finiteIndex_le {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ N ≤ H

end WantedExt.GroupTheory.FiniteIndexNormalSubgroupWanted
