/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# Restriction through Shapiro's lemma

Let `k` be a commutative ring, `G` a group, `H ≤ G` a subgroup and `A` a `k`-linear
representation of `G`. Restriction `Hⁿ(G, A) ⟶ Hⁿ(H, Res_H A)` is the map induced by the unit
`A ⟶ Coind_H^G(Res_H A)`, `a ↦ (g ↦ g • a)`, of `Res_H ⊣ Coind_H^G`, followed by Shapiro's
isomorphism `Hⁿ(G, Coind_H^G(Res_H A)) ≅ Hⁿ(H, Res_H A)`.

## Main results

* `MathlibExt.RepresentationTheory.RestrictionThroughShapiroWanted.
  map_subtype_eq_map_unit_comp_coindIso`: the restriction equation above; it is
  `groupCohomology.map_subtype_eq_map_unit_comp_coindIso`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition, version 2.3 (May 2020), Chapter I, §6, the map `i` before Proposition (1.6.5),
  p. 63, and its right-hand diagram, pp. 63–64.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.27(b), p. 69.
-/

@[expose] public section

universe u

namespace MathlibExt.RepresentationTheory.RestrictionThroughShapiroWanted

open CategoryTheory

/-- **Restriction through Shapiro's lemma.** Let `k` be a commutative ring, `G` a group,
`H ≤ G` a subgroup, and `A` a `k`-linear representation of `G`. For every `n : ℕ`,
restriction `Hⁿ(G, A) ⟶ Hⁿ(H, Res_H A)` equals the map induced by the unit
`A ⟶ Coind_H^G(Res_H A)`, `a ↦ (g ↦ g • a)`, of `Res_H ⊣ Coind_H^G`, followed by
Shapiro's isomorphism `Hⁿ(G, Coind_H^G(Res_H A)) ≅ Hⁿ(H, Res_H A)`.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
electronic edition, version 2.3 (May 2020), Chapter I, §6, the map `i` before
Proposition (1.6.5), p. 63, and its right-hand diagram, pp. 63–64;
J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II,
Example 1.27(b), p. 69. -/
public theorem map_subtype_eq_map_unit_comp_coindIso
    {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n =
      groupCohomology.map (MonoidHom.id G)
        ((Rep.resCoindAdjunction k H.subtype).unit.app A) n ≫
          (groupCohomology.coindIso (Rep.res H.subtype A) n).hom :=
  groupCohomology.map_subtype_eq_map_unit_comp_coindIso A n

end MathlibExt.RepresentationTheory.RestrictionThroughShapiroWanted
