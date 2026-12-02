/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# Corestriction in degree zero is the norm

Let `k` be a commutative ring, `G` a group, `H ≤ G` a subgroup of finite index and `A` a `k`-linear
`G`-representation. Under the identifications `groupCohomology.H0Iso` of `H⁰(H, Res_H A)` with
`A^H` and of `H⁰(G, A)` with `A^G`, the corestriction `groupCohomology.cor H A 0` is the norm
`A^H → A^G`, `a ↦ ∑_{σ ∈ G/H} σ a`, the sum over a system of representatives of the left cosets
(`groupCohomology.cor_zero_apply`).

In degree `0` the inverse of Shapiro's isomorphism sends `a ∈ A^H` to the constant function with
value `a` in `Coind_H^G(Res_H A)` (Shapiro's isomorphism is evaluation at `1`,
`groupCohomology.coindIso_hom_eq`), and the counit `Coind_H^G(Res_H A) ⟶ A` of
`Coind_H^G ⊣ Res_H` sends it to `∑ σ a`.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29, p. 70.
-/

@[expose] public section

universe u

open CategoryTheory Rep TensorProduct

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) [H.FiniteIndex]
  [DecidableRel (QuotientGroup.rightRel H)]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

-- The constant function `G → A` with value an `H`-invariant vector `a`, as an element of
-- `Coind_H^G(Res_H A)`.
private def constCoind (A : Rep.{u} k G) (x : (res H.subtype A).ρ.invariants) :
    coind H.subtype (res H.subtype A) :=
  ⟨fun _ => (x : A), fun h _ => (x.2 h).symm⟩

-- The constant function is `G`-invariant.
omit [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)] in
private lemma constCoind_mem (A : Rep.{u} k G) (x : (res H.subtype A).ρ.invariants) :
    constCoind H A x ∈ (coind H.subtype (res H.subtype A)).ρ.invariants :=
  fun _ => rfl

-- The counit `Coind_H^G(Res_H A) ⟶ A` sends the constant function with value `a` to
-- `∑ g⁻¹ a`, where `g` runs over representatives of the right cosets `H g`.
private lemma counit_constCoind (A : Rep.{u} k G) (x : (res H.subtype A).ρ.invariants) :
    ((coindResAdjunction k H).counit.app A).hom (constCoind H A x) =
      ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ q.out⁻¹ (x : A) := by
  simp only [coindResAdjunction_counit_app, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  change ((indResAdjunction k H.subtype).counit.app A).hom
    (coindToInd (res H.subtype A) (constCoind H A x)) = _
  rw [coindToInd_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  simp only [Quotient.liftOn_mk]
  change ((indResAdjunction k H.subtype).counit.app A).hom
    (Representation.Coinvariants.mk _ (MonoidAlgebra.single q.out 1 ⊗ₜ[k] (x : A))) = _
  simp [indResAdjunction, indResHomEquiv]

-- In degree `0`, Shapiro's isomorphism sends the class of the constant function with value `a` to
-- the class of `a`.
omit [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)] in
private lemma coindIso_hom_H0Iso_inv_constCoind (A : Rep.{u} k G)
    (x : (res H.subtype A).ρ.invariants) :
    (coindIso (res H.subtype A) 0).hom
        ((H0Iso (coind H.subtype (res H.subtype A))).inv ⟨_, constCoind_mem H A x⟩) =
      (H0Iso (res H.subtype A)).inv x := by
  have key := congrArg (fun φ => φ ((H0Iso (coind H.subtype (res H.subtype A))).inv
      ⟨_, constCoind_mem H A x⟩))
    (map_H0Iso_hom_f H.subtype ((resCoindAdjunction k H.subtype).counit.app (res H.subtype A)))
  simp only [ConcreteCategory.comp_apply, shortComplexH0_f] at key
  erw [Iso.inv_hom_id_apply] at key
  rw [coindIso_hom_eq]
  exact (Iso.hom_inv_id_apply _ _).symm.trans (congrArg _ (Subtype.ext key))

/-- **Corestriction in degree zero is the norm.** Let `k` be a commutative ring, `G` a group,
`H ≤ G` a subgroup of finite index and `A` a `k`-linear `G`-representation. Under the
identifications `groupCohomology.H0Iso` of `H⁰(H, Res_H A)` with the `H`-invariants `A^H` and of
`H⁰(G, A)` with the `G`-invariants `A^G`, the corestriction `groupCohomology.cor H A 0` is the norm
`N_{G/H} : A^H → A^G`, `a ↦ ∑_{σ ∈ G/H} σ a`, where `σ` runs over a system of representatives
(`Quotient.out`) of the left cosets `σ H`.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29, p. 70,
where `Nm_{G/H} m = ∑_{s ∈ S} s m` for a set `S` of left coset representatives is extended to
`Cor` through Shapiro's lemma and the map `φ ↦ ∑_{s ∈ S} s φ(s⁻¹)`. -/
theorem cor_zero_apply (A : Rep.{u} k G) (x : (res H.subtype A).ρ.invariants) :
    ((H0Iso A).hom (cor H A 0 ((H0Iso (res H.subtype A)).inv x)) : A) =
      ∑ q : G ⧸ H, A.ρ q.out (x : A) := by
  have hsh := coindIso_hom_H0Iso_inv_constCoind H A x
  have hinv : (coindIso (res H.subtype A) 0).inv ((H0Iso (res H.subtype A)).inv x) =
      (H0Iso (coind H.subtype (res H.subtype A))).inv ⟨_, constCoind_mem H A x⟩ := by
    rw [← hsh, Iso.hom_inv_id_apply]
  have hmap := congrArg (fun φ => φ ((H0Iso (coind H.subtype (res H.subtype A))).inv
      ⟨_, constCoind_mem H A x⟩)) (map_id_comp_H0Iso_hom ((coindResAdjunction k H).counit.app A))
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [cor, ConcreteCategory.comp_apply, hinv]
  erw [hmap, Iso.inv_hom_id_apply]
  change ((coindResAdjunction k H).counit.app A).hom (constCoind H A x) = _
  rw [counit_constCoind]
  refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) _ _
    fun p => ?_
  obtain ⟨h, hh⟩ : ∃ h : H, ((QuotientGroup.quotientRightRelEquivQuotientLeftRel H p).out : G) =
      p.out⁻¹ * h := by
    have e : (QuotientGroup.quotientRightRelEquivQuotientLeftRel H p) =
        (QuotientGroup.mk (p.out⁻¹) : G ⧸ H) := by
      conv_lhs => rw [← Quotient.out_eq p]
      rfl
    have := QuotientGroup.leftRel_apply.mp (Quotient.exact (e.symm.trans
      (Quotient.out_eq _).symm))
    exact ⟨⟨_, this⟩, by simp⟩
  rw [hh, map_mul]
  exact congrArg _ (x.2 h).symm

end groupCohomology
