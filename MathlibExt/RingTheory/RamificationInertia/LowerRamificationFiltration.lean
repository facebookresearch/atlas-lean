/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.RamificationQuotients

/-!
# The lower ramification filtration

The lower ramification groups at the maximal ideal of a discrete valuation ring, for a finite
faithful action by ring automorphisms, are a decreasing normal filtration with the usual endpoint
and inertia normalizations and trivial tail. This includes the action of a finite Galois group on
the ring of integers of an extension of complete discretely valued fields. The stronger form
needs neither completeness nor a residue-field hypothesis nor a generator of the ring as an
algebra: eventual triviality uses faithfulness, finiteness, and the separated ideal powers.

## References

* Jean-Marc Fontaine and Yi Ouyang, *Theory of p-adic Galois Representations*, draft of
  2022-05-26, §1.3.1, Proposition 1.59 (p. 22).
* `LowerRamificationGroups` gives the normality and normalization results;
  `RamificationQuotients` gives `Ideal.exists_ramificationGroup_eq_bot` without monogenicity.
-/

public section

namespace MathlibExt.RingTheory

open Ideal IsLocalRing

/-- **The lower ramification groups form a decreasing normal filtration.** Let `B` be a
commutative domain that is a discrete valuation ring and let the finite group `G` act faithfully
on it by ring automorphisms. At its maximal ideal `P`, `Gᵢ = ramificationGroup G P i` decreases
with the integer index, and each `Gᵢ` is normal in `G`. At `-1` the group is all of `G`, at `0`
it is the subgroup acting trivially on `B ⧸ P`, and it is trivial from some integer index onward.
The defining exponent is `(i + 1).toNat`, so the filtration also includes indices below `-1`.
This generalizes Fontaine–Ouyang, §1.3.1, Proposition 1.59 (p. 22). -/
theorem lower_ramification_filtration (G B : Type*) [Group G] [Finite G] [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] [MulSemiringAction G B] [FaithfulSMul G B] :
    let P := maximalIdeal B
    let F := ramificationGroup G P
    Antitone F ∧ (∀ i, (F i).Normal) ∧ F (-1) = ⊤ ∧ F 0 = inertia G P ∧
      ∃ N : ℤ, ∀ i, N ≤ i → F i = ⊥ := by
  let P := maximalIdeal B
  have hF := ramificationGroup_antitone G P
  refine ⟨hF, ramificationGroup_maximalIdeal_normal G, ramificationGroup_neg_one G P,
    ramificationGroup_zero G P, ?_⟩
  obtain ⟨N, hN⟩ := exists_ramificationGroup_eq_bot (G := G) (B := B)
  exact ⟨N, fun i hi => le_bot_iff.mp ((hF hi).trans_eq hN)⟩

end MathlibExt.RingTheory
