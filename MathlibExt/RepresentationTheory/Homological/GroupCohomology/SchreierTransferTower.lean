/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierTransversalComposition
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeTwo
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree
public import Mathlib.GroupTheory.Index

/-!
# **Schreier cochain transfer through a finite-index subgroup tower**

For \(K\le H\le G\), let \(S\) be a right \(K\)-transversal in \(H\)
and \(T\) a right \(H\)-transversal in \(G\). The actual product
transversal \(ST\) has representatives \(st\). Its inverse weight is
\((st)^{-1}=t^{-1}s^{-1}\), and its Schreier factors are the two
successive factors. Consequently the degree-zero, one- and two-cochain
transfers are the composites of the two original transfers.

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

local instance image_subtype_finiteIndex : (K.map H.subtype).FiniteIndex :=
  (Subgroup.finiteIndex_iff).2 (by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.index_ne_zero K) (Subgroup.index_ne_zero H))

local instance rightTransversal_fintype (T : H.RightTransversal) : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

local instance lowerTransversal_fintype (S : K.RightTransversal) : Fintype (S : Set H) :=
  @Fintype.ofFinite (S : Set H) S.2.finite_right

local instance productTransversal_fintype (S : K.RightTransversal) (T : H.RightTransversal) :
    Fintype (S.product T : Set G) :=
  @Fintype.ofFinite (S.product T : Set G) (S.product T).2.finite_right

/-- **The norm composes through the subgroup tower.** For a
\(k\)-linear \(G\)-representation \(A\), \(x\in A\), and the
finite-index tower \(K\le H\le G\),
\(N_{ST}^A(x)=N_T^A(N_S^{A|_H}(x))\).

Source: derived here.
-/
theorem corestrictionZero_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal) (x : A) :
    corestrictionZero A (S.product T) x =
      corestrictionZero A T (corestrictionZero (res H.subtype A) S x) := by
  classical
  rw [corestrictionZero_apply, corestrictionZero_apply]
  simp_rw [corestrictionZero_apply]
  calc
    (∑ p : (S.product T : Set G), A.ρ (p : G)⁻¹ x) =
        ∑ z : (S : Set H) × (T : Set G), A.ρ (S.productEquiv T z : G)⁻¹ x :=
      (Fintype.sum_equiv (S.productEquiv T) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      rw [productEquiv_coe_apply]
      change A.ρ (((s : H) : G) * (t : G))⁻¹ x =
        A.ρ (t : G)⁻¹ (A.ρ ((s : H) : G)⁻¹ x)
      rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

/-- **One-cochain transfer composes through the actual product transversal.**
Let \(\iota_K:K\cong\operatorname{im}(K\to G)\) be the canonical subgroup
image equivalence. For \(c:K\to A\),
\[
L^1_{ST}(c\circ\iota_K^{-1})=L^1_T(L^1_S(c)).
\]
Both sides retain their original coefficient actions and Schreier factors.

Source: derived here.
-/
theorem corestrictionCochainOne_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal) (f : K → A) (g : G) :
    corestrictionCochainOne A (S.product T)
        (fun h => f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h)) g =
      corestrictionCochainOne A T
        (corestrictionCochainOne (res H.subtype A) S f) g := by
  classical
  rw [corestrictionCochainOne_apply, corestrictionCochainOne_apply]
  simp_rw [corestrictionCochainOne_apply]
  let e := K.equivMapOfInjective H.subtype H.subtype_injective
  calc
    (∑ p : (S.product T : Set G),
        A.ρ (p : G)⁻¹ (f (e.symm ((S.product T).schreierFactor p g)))) =
        ∑ z : (S : Set H) × (T : Set G),
          A.ρ (S.productEquiv T z : G)⁻¹
            (f (e.symm ((S.product T).schreierFactor (S.productEquiv T z) g))) :=
      (Fintype.sum_equiv (S.productEquiv T) _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [map_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      rw [productEquiv_coe_apply, product_schreierFactor]
      change A.ρ (((s : H) : G) * (t : G))⁻¹
          (f (e.symm (e (S.schreierFactor s (T.schreierFactor t g))))) = _
      rw [e.symm_apply_apply, mul_inv_rev, map_mul, mul_apply_eq_comp]

/-- **Two-cochain transfer composes through the subgroup tower.** With
the same canonical \(\iota_K\), for \(z:K\times K\to A\),
\[
L^2_{ST}(z\circ(\iota_K^{-1}\times\iota_K^{-1}))=L^2_T(L^2_S(z)).
\]
The second factor uses the representative produced by the first step.

Source: derived here.
-/
theorem corestrictionCochainTwo_product (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal) (f : K × K → A) (g₁ g₂ : G) :
    corestrictionCochainTwo A (S.product T)
        (fun h => f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h.1,
          (K.equivMapOfInjective H.subtype H.subtype_injective).symm h.2)) (g₁, g₂) =
      corestrictionCochainTwo A T
        (corestrictionCochainTwo (res H.subtype A) S f) (g₁, g₂) := by
  classical
  rw [corestrictionCochainTwo_apply, corestrictionCochainTwo_apply]
  simp_rw [corestrictionCochainTwo_apply]
  let e := K.equivMapOfInjective H.subtype H.subtype_injective
  let value (p : (S.product T : Set G)) :=
    A.ρ (p : G)⁻¹ (f (e.symm ((S.product T).schreierFactor p g₁),
      e.symm ((S.product T).schreierFactor ((S.product T).schreierRep p g₁) g₂)))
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
        product_schreierFactor]
      change A.ρ (((s : H) : G) * (t : G))⁻¹
          (f (e.symm (e (S.schreierFactor s (T.schreierFactor t g₁))),
            e.symm (e (S.schreierFactor (S.schreierRep s (T.schreierFactor t g₁))
              (T.schreierFactor (T.schreierRep t g₁) g₂))))) = _
      rw [e.symm_apply_apply, e.symm_apply_apply, mul_inv_rev, map_mul, mul_apply_eq_comp]

section Corestriction
variable [DecidableRel (QuotientGroup.rightRel H)]
  [DecidableRel (QuotientGroup.rightRel K)]
  [DecidableRel (QuotientGroup.rightRel (K.map H.subtype))]

/-- **Degree-one native corestriction composes on the original cocycle.**
Let \(c\in Z^1(K,A|_K)\), and let \(c\prime\) be its relabeling on
\(\operatorname{im}(K\to G)\) by the canonical subgroup equivalence.
Then
\[
\operatorname{cor}_{\operatorname{im}K}^{G}([c\prime])=
\operatorname{cor}_{H}^{G}(\operatorname{cor}_{K}^{H}([c])).
\]
The input equality is the cochain relabeling, not an assumed equality
of corestrictions.

Source: derived here.
-/
theorem cor_tower_H1π (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal)
    (f : cocycles₁ (res K.subtype (res H.subtype A)))
    (f' : cocycles₁ (res (K.map H.subtype).subtype A))
    (hf : ∀ h, f' h = f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h)) :
    cor (K.map H.subtype) A 1 (H1π (res (K.map H.subtype).subtype A) f') =
      cor H A 1 (cor K (res H.subtype A) 1
        (H1π (res K.subtype (res H.subtype A)) f)) := by
  rw [cor_H1π_rightTransversal A (S.product T),
    cor_H1π_rightTransversal (res H.subtype A) S, cor_H1π_rightTransversal A T]
  congr 1
  apply cocycles₁_ext
  intro g
  change corestrictionCochainOne A (S.product T) f' g =
    corestrictionCochainOne A T (corestrictionCochainOne (res H.subtype A) S f) g
  have hfun : (f' : K.map H.subtype → A) =
      fun h => f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h) :=
    funext hf
  rw [hfun, corestrictionCochainOne_product]

/-- **Degree-two native corestriction composes on a relabeled cocycle.**
For \(z\in Z^2(K,A|_K)\) and its canonical two-coordinate relabeling
\(z\prime\) on the image subgroup,
\[
\operatorname{cor}_{\operatorname{im}K}^{G}([z\prime])=
\operatorname{cor}_{H}^{G}(\operatorname{cor}_{K}^{H}([z])).
\]
Both sides use the existing native corestriction in degree two.

Source: derived here.
-/
theorem cor_tower_H2π (A : Rep k G)
    (S : K.RightTransversal) (T : H.RightTransversal)
    (f : cocycles₂ (res K.subtype (res H.subtype A)))
    (f' : cocycles₂ (res (K.map H.subtype).subtype A))
    (hf : ∀ h₁ h₂, f' (h₁, h₂) =
      f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h₁,
        (K.equivMapOfInjective H.subtype H.subtype_injective).symm h₂)) :
    cor (K.map H.subtype) A 2 (H2π (res (K.map H.subtype).subtype A) f') =
      cor H A 2 (cor K (res H.subtype A) 2
        (H2π (res K.subtype (res H.subtype A)) f)) := by
  rw [cor_H2π_rightTransversal A (S.product T),
    cor_H2π_rightTransversal (res H.subtype A) S, cor_H2π_rightTransversal A T]
  congr 1
  apply cocycles₂_ext
  intro g₁ g₂
  change corestrictionCochainTwo A (S.product T) f' (g₁, g₂) =
    corestrictionCochainTwo A T
      (corestrictionCochainTwo (res H.subtype A) S f) (g₁, g₂)
  have hfun : (f' : K.map H.subtype × K.map H.subtype → A) =
      fun h => f ((K.equivMapOfInjective H.subtype H.subtype_injective).symm h.1,
        (K.equivMapOfInjective H.subtype H.subtype_injective).symm h.2) := by
    funext h
    exact hf h.1 h.2
  rw [hfun, corestrictionCochainTwo_product]

end Corestriction

end groupCohomology
