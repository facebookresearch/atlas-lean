/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Nilpotent

namespace MathlibExt.GroupTheory.NilpotentOfUpperCentralQuotientWanted

/-- **Nilpotency from a quotient by a subgroup in the upper central series.**
Let `G` be a group and `N` a normal subgroup contained in the `i`th term of the upper
central series, where `i : ℕ`. If `G ⧸ N` is nilpotent, then `G` is nilpotent.

Source: Keith Conrad,
[*Subgroup series I*](https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf),
Theorem 5.14, p. 18. -/
public theorem_wanted isNilpotent_of_quotient_of_le_upperCentralSeries
    {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (i : ℕ)
    (hN_le : N ≤ Subgroup.upperCentralSeries G i)
    (hquot : Group.IsNilpotent (G ⧸ N)) : Group.IsNilpotent G

end MathlibExt.GroupTheory.NilpotentOfUpperCentralQuotientWanted
