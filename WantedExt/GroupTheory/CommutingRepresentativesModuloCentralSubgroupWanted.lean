/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Coset.Defs

@[expose] public section

namespace MathlibExt.GroupTheory.CommutingRepresentativesModuloCentralSubgroupWanted

/-- **Commuting representatives modulo a central subgroup.** Let `H` be a subgroup of the
center of a group `G`. If there is a choice of one representative in `G` for each coset in
`G ⧸ H` such that any two chosen representatives commute, then `G` is abelian.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 4, Remark 4.20 and the
preceding proof of Lemma 4.19, p. 63, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted isMulCommutative_of_commuting_representatives
    (G : Type*) [Group G] (H : Subgroup G) (hH : H ≤ Subgroup.center G)
    (s : G ⧸ H → G) (hs : ∀ q, QuotientGroup.mk (s q) = q)
    (hcomm : ∀ q r, Commute (s q) (s r)) : IsMulCommutative G

end MathlibExt.GroupTheory.CommutingRepresentativesModuloCentralSubgroupWanted
