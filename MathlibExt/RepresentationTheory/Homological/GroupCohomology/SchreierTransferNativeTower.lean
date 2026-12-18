/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferTower
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeThree

/-!
# **Native short-complex composition through the subgroup image**

For \(K\le H\le G\), the canonical \(K\cong\operatorname{im}(K\to G)\)
gives an actual coefficient identity and native cochain relabeling map.
The product-transversal transfers compose with this relabeling to the two
successive native degree-one and degree-two short-complex transfers.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep Subgroup.RightTransversal

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]
  {H : Subgroup G} {K : Subgroup H} [H.FiniteIndex] [K.FiniteIndex]

local instance image_finiteIndex : (K.map H.subtype).FiniteIndex :=
  (Subgroup.finiteIndex_iff).2 (by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.index_ne_zero K) (Subgroup.index_ne_zero H))

local instance source_fintype (T : H.RightTransversal) : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right
local instance lower_fintype (S : K.RightTransversal) : Fintype (S : Set H) :=
  @Fintype.ofFinite (S : Set H) S.2.finite_right
local instance product_fintype (S : K.RightTransversal) (T : H.RightTransversal) :
    Fintype (S.product T : Set G) :=
  @Fintype.ofFinite (S.product T : Set G) (S.product T).2.finite_right

/-- **The coefficient identity for the canonical image subgroup.** The
inverse of \(e_K:K\cong\operatorname{im}(K\to G)\) identifies the two
restricted actions on the original coefficient module \(A\).

Source: derived here.
-/
def subgroupImageCoefficientHom (A : Rep k G) :
    res (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom
        (res K.subtype (res H.subtype A)) ⟶ res (K.map H.subtype).subtype A := by
  refine Rep.ofHom ⟨LinearMap.id, ?_⟩
  intro h
  ext x
  change A.ρ ((((K.equivMapOfInjective H.subtype H.subtype_injective).symm h : K) : H) : G)
      x = A.ρ (h : G) x
  have hh := congrArg Subtype.val
    ((K.equivMapOfInjective H.subtype H.subtype_injective).apply_symm_apply h)
  change ((((K.equivMapOfInjective H.subtype H.subtype_injective).symm h : K) : H) : G) =
    (h : G) at hh
  rw [hh]

/-- **The image coefficient map is literally the identity on vectors.**
For \(x\in A\), the canonical relabeling has coefficient value \(x\).

Source: derived here.
-/
@[simp]
theorem subgroupImageCoefficientHom_apply (A : Rep k G) (x : A) :
    (subgroupImageCoefficientHom (K := K) A).hom x = x := rfl

/-- **The three-factor cochain transfer composes through the tower.**
The native image relabeling in all three coordinates satisfies
\(L^3_{ST}(z\circ(e_K^{-1})^3)=L^3_T(L^3_S(z))\).

Source: derived here.
-/
theorem corestrictionCochainThree_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal)
    (f : K × K × K → A) (g₁ g₂ g₃ : G) :
    corestrictionCochainThree A (S.product T)
        (fun h => f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h.1,
          (K.equivMapOfInjective H.subtype H.subtype_injective).symm h.2.1,
          (K.equivMapOfInjective H.subtype H.subtype_injective).symm h.2.2)) (g₁, g₂, g₃) =
      corestrictionCochainThree A T
        (corestrictionCochainThree (res H.subtype A) S f) (g₁, g₂, g₃) := by
  classical
  rw [corestrictionCochainThree_apply, corestrictionCochainThree_apply]
  simp_rw [corestrictionCochainThree_apply]
  let e := K.equivMapOfInjective H.subtype H.subtype_injective
  let value (p : (S.product T : Set G)) :=
    A.ρ (p : G)⁻¹ (f (e.symm ((S.product T).schreierFactor p g₁),
      e.symm ((S.product T).schreierFactor ((S.product T).schreierRep p g₁) g₂),
      e.symm ((S.product T).schreierFactor
        ((S.product T).schreierRep ((S.product T).schreierRep p g₁) g₂) g₃)))
  calc
    (∑ p : (S.product T : Set G), value p) =
        ∑ z : (S : Set H) × (T : Set G), value (S.productEquiv T z) :=
      (Fintype.sum_equiv (S.productEquiv T) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      dsimp only [value]
      rw [productEquiv_coe_apply, product_schreierFactor, product_schreierRep,
        product_schreierFactor, product_schreierRep, product_schreierFactor]
      rw [e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
      change A.ρ (((s : H) : G) * (t : G))⁻¹ _ =
        A.ρ (t : G)⁻¹ (A.ρ ((s : H) : G)⁻¹ _)
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

/-- **The actual degree-one short-complex transfers compose.** Let
\(\chi_1\) be the native cochain map of \(e_K^{-1}\) with the canonical
coefficient identity. Then \(\chi_1;\mathcal T^1_{ST}
=\mathcal T^1_S;\mathcal T^1_T\).

Source: derived here.
-/
theorem schreierTransferShortComplexH1_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal) :
    mapShortComplexH1 (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom
        (subgroupImageCoefficientHom (K := K) A) ≫
        schreierTransferShortComplexH1 A (S.product T) =
      schreierTransferShortComplexH1 (res H.subtype A) S ≫
        schreierTransferShortComplexH1 A T := by
  apply ShortComplex.Hom.ext
  · ext x
    exact corestrictionZero_product A S T x
  · ext f
    funext g
    exact corestrictionCochainOne_product A S T f g
  · ext f
    funext g
    exact corestrictionCochainTwo_product A S T f g.1 g.2

/-- **The actual degree-two short-complex transfers compose.** The
native relabeling \(\chi_2\) has the original one-, two-, and
three-coordinate maps, and \(\chi_2;\mathcal T^2_{ST}
=\mathcal T^2_S;\mathcal T^2_T\).

Source: derived here.
-/
theorem schreierTransferShortComplexH2_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal) :
    mapShortComplexH2 (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom
        (subgroupImageCoefficientHom (K := K) A) ≫
        schreierTransferShortComplexH2 A (S.product T) =
      schreierTransferShortComplexH2 (res H.subtype A) S ≫
        schreierTransferShortComplexH2 A T := by
  apply ShortComplex.Hom.ext
  · ext f
    funext g
    exact corestrictionCochainOne_product A S T f g
  · ext f
    funext g
    exact corestrictionCochainTwo_product A S T f g.1 g.2
  · ext f
    funext g
    exact corestrictionCochainThree_product A S T f g.1 g.2.1 g.2.2

end groupCohomology
