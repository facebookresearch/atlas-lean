/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.GroupTheory.Index

/-!
# The coinduction unit followed by the norm

For a subgroup `H` of finite index in `G` and a representation `A` of `G`, the unit
`A → Coind_H^G (Res_H A)` of restriction and coinduction, followed by the counit
`Coind_H^G (Res_H A) → A` of the adjunction that makes coinduction left adjoint to restriction,
is multiplication by the index `(G : H)`: the unit sends `a` to `g ↦ g a`, and the counit sums
the resulting constant terms over the right cosets of `H`.

## References

* J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
  version 4.03 (2020), Chapter II, proof of Proposition 1.30, p. 70.
-/

open CategoryTheory

public section

namespace Rep

universe u v

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The coinduction unit followed by the norm is multiplication by the index.** Let $k$ be a
commutative ring, $G$ a group, $H$ a subgroup of $G$ of finite index $(G : H)$ and $A$ a
$k$-linear representation of $G$. Let $\iota_A \colon A \to
\operatorname{Coind}_H^G(\operatorname{Res}_H A)$ be the unit at $A$ of the adjunction in which
coinduction is right adjoint to restriction to $H$, and let $\nu_A \colon
\operatorname{Coind}_H^G(\operatorname{Res}_H A) \to A$ be the counit at $A$ of the adjunction in
which coinduction is left adjoint to restriction to $H$ (an adjunction defined given a decision
procedure for whether two elements of $G$ lie in the same right coset of $H$). Then
$\nu_A \circ \iota_A = (G : H) \cdot \mathrm{id}_A$ as morphisms of representations $A \to A$.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, proof of
Proposition 1.30, p. 70, <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, which shows that
the map $M \to \operatorname{Ind}_H^G(M)$ sending $m$ to $g \mapsto gm$, followed by the map
$\varphi \mapsto \sum_s s\,\varphi(s^{-1})$ back to $M$, the sum over representatives $s$ of
the left cosets of $H$, is multiplication by $(G : H)$; the identification of these maps with
the unit and the counit of the two adjunctions is derived here. -/
theorem resCoindAdjunction_unit_comp_coindResAdjunction_counit {k : Type u} {G : Type v}
    [CommRing k] [Group G] (H : Subgroup G) [H.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel H)] (A : Rep.{max u v} k G) :
    (Rep.resCoindAdjunction k H.subtype).unit.app A ≫
        (Rep.coindResAdjunction.{max u v} k H).counit.app A = H.index • 𝟙 A := by
  ext a
  simp only [Rep.coindResAdjunction_counit_app,
    Adjunction.mkOfHomEquiv_unit_app, Rep.indResAdjunction,
    Adjunction.mkOfHomEquiv_counit_app]
  change ((Rep.resCoindHomEquiv H.subtype A ((Rep.resFunctor H.subtype).obj A) (𝟙 _) ≫
      (Rep.res H.subtype A).indCoindIso.inv ≫
      (Rep.indResHomEquiv H.subtype ((Rep.resFunctor H.subtype).obj A) A).symm
        (𝟙 _))).hom.toLinearMap a = _
  simp only [Rep.resCoindHomEquiv_apply, Rep.indResHomEquiv_symm_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp,
    Function.comp_apply, Rep.hom_ofHom,
    Representation.IntertwiningMap.coe_toLinearMap]
  have hinv : ∀ x, (Rep.Hom.hom (Rep.res H.subtype A).indCoindIso.inv) x =
      (Rep.res H.subtype A).coindToInd x :=
    fun x => rfl
  have hunit : ∀ g : G, ((Rep.Hom.hom (Rep.resCoindToHom H.subtype A
      (Rep.of (MonoidHom.comp A.ρ H.subtype))
      (𝟙 (Rep.res H.subtype A)))) a).1 g = A.ρ g a := fun g => rfl
  simp only [hinv]
  erw [Rep.coindToInd_apply]
  rw [map_sum]
  rw [Finset.sum_congr rfl (g := fun _ => a) ?_]
  · rw [Finset.sum_const, Finset.card_univ, Rep.nsmul_hom]
    change _ = H.index • a
    rw [Fintype.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H),
      ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
  · intro q _
    induction q using Quotient.inductionOn with
    | h g =>
      simp only [Quotient.liftOn_mk, LinearMap.comp_apply, TensorProduct.mk_apply,
        Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, Finsupp.lift_apply,
        MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, LinearEquiv.coe_coe,
        Finsupp.sum_single_index, zero_smul, one_smul, hunit, Rep.hom_id,
        Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.id_apply]
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

end Rep
