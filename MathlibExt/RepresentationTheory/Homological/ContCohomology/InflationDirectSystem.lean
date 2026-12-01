/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.Conjugation
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The direct system of inflation maps

For a topological group `G`, a topological representation `A` of `G` over a commutative
topological ring `k` and normal subgroups `V ≤ U` of `G`, the projection `G ⧸ V → G ⧸ U` and the
inclusion `A^U ⊆ A^V` form a compatible pair, which induces
`ContinuousCohomology.inflationTransition A h n : Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`. Then:

* `ContinuousCohomology.inflationTransition_comp_inflation`: followed by inflation from `G ⧸ V`,
  it is inflation from `G ⧸ U`;
* `ContinuousCohomology.inflationTransition_self` and
  `ContinuousCohomology.inflationTransition_comp`: the transition maps form a direct system;
* `ContinuousCohomology.directedSystem_inflationTransition`: over the open normal subgroups of
  `G`, ordered by reverse inclusion, the transition maps make the groups `Hⁿ(G ⧸ U, A^U)` a
  `DirectedSystem`.

## References

* R. Sharifi, *Group and Galois Cohomology*, lecture notes, Proposition 2.2.16, p. 67: the groups
  `Hⁱ(G/N, A^N)` for the open normal subgroups `N` of a profinite group `G`, with the direct limit
  taken with respect to inflation maps.
* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, §4, before Proposition 4.2,
  p. 87: the inflation maps `C^r(G/H, M^H) → C^r_cts(G, M)` and their direct limit over the open
  normal subgroups `H`.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- The transition map: for normal subgroups `V ≤ U`, the map `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`
-- induced by the compatible pair of the projection `G ⧸ V → G ⧸ U` and the inclusion
-- `A^U ⊆ A^V`.
noncomputable def inflationTransition (A : TopRep k G) {U V : Subgroup G} [U.Normal] [V.Normal]
    (h : V ≤ U) (n : ℕ) :
    continuousCohomology n (A.quotientToInvariants U) ⟶
      continuousCohomology n (A.quotientToInvariants V) :=
  map
    { toMonoidHom := QuotientGroup.map V U (MonoidHom.id G) h
      continuous_toFun := (QuotientGroup.isQuotientMap_mk V).continuous_iff.2
        (QuotientGroup.continuous_mk (N := U)) }
    (TopRep.ofHom
      { toContinuousLinearMap := (ContinuousLinearMap.id k A).restrict
          (p := Representation.invariants (A.ρ.toRepresentation.comp U.subtype))
          (q := Representation.invariants (A.ρ.toRepresentation.comp V.subtype))
          fun _ hx g ↦ hx ⟨g, h g.2⟩
        isIntertwining' := fun c ↦ by
          induction c using QuotientGroup.induction_on
          ext
          rfl })
    n

-- Followed by inflation from `G ⧸ V`, the transition map is inflation from `G ⧸ U`.
theorem inflationTransition_comp_inflation (A : TopRep k G) {U V : Subgroup G} [U.Normal]
    [V.Normal] (h : V ≤ U) (n : ℕ) :
    inflationTransition A h n ≫ inflation V A n = inflation U A n :=
  (map_comp _ _ _ _ n).symm.trans
    (map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _ (fun _ ↦ rfl) n)

-- The transition map from `U` to itself is the identity.
theorem inflationTransition_self (A : TopRep k G) (U : Subgroup G) [U.Normal] (n : ℕ) :
    inflationTransition A (le_refl U) n = 𝟙 _ := by
  refine (map_congr (φ' := ContinuousMonoidHom.id (G ⧸ U)) ?_ _ (𝟙 _)
    (fun _ ↦ Subtype.ext rfl) n).trans (map_id _ n)
  ext c
  induction c using QuotientGroup.induction_on
  rfl

-- The transition maps compose: for `W ≤ V ≤ U`, the transition from `U` to `V` followed by the
-- one from `V` to `W` is the one from `U` to `W`.
theorem inflationTransition_comp (A : TopRep k G) {U V W : Subgroup G} [U.Normal] [V.Normal]
    [W.Normal] (hVU : V ≤ U) (hWV : W ≤ V) (n : ℕ) :
    inflationTransition A hVU n ≫ inflationTransition A hWV n =
      inflationTransition A (hWV.trans hVU) n := by
  refine (map_comp _ _ _ _ n).symm.trans (map_congr ?_ _ _ (fun _ ↦ Subtype.ext rfl) n)
  ext c
  induction c using QuotientGroup.induction_on
  rfl

-- Over the open normal subgroups of `G`, ordered by reverse inclusion, the transition maps make
-- the groups `Hⁿ(G ⧸ U, A^U)` a direct system.
theorem directedSystem_inflationTransition (A : TopRep k G) (n : ℕ) :
    DirectedSystem
      (fun U : (OpenNormalSubgroup G)ᵒᵈ ↦
        (continuousCohomology n (A.quotientToInvariants (OrderDual.ofDual U).toSubgroup) :
          Type _))
      (fun U V h ↦ (inflationTransition A (U := (OrderDual.ofDual U).toSubgroup)
        (V := (OrderDual.ofDual V).toSubgroup) h n).hom) where
  map_self _ x :=
    congrArg (fun f ↦ TopModuleCat.Hom.hom f x) (inflationTransition_self A _ n)
  map_map {W V U} hUV hVW x :=
    congrArg (fun f ↦ TopModuleCat.Hom.hom f x)
      (inflationTransition_comp A (U := (OrderDual.ofDual U).toSubgroup)
        (V := (OrderDual.ofDual V).toSubgroup) (W := (OrderDual.ofDual W).toSubgroup)
        (fun _ hx ↦ hUV hx) (fun _ hx ↦ hVW hx) n)

end ContinuousCohomology

end
