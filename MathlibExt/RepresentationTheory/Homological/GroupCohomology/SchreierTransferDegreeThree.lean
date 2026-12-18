/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferShortComplex

/-!
# **The next Schreier cochain term and native degree-two homology map**

The third cochain transfer uses the three successive Schreier factors.
Its commutation with \(d^2\) completes a morphism between the actual
degree-two short complexes \(C^1\to C^2\to C^3\). Native cycles are the
existing transferred two-cocycles, and the native homology map is the
degree-two finite-index corestriction under the original \(H^2\) charts.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G} [H.FiniteIndex]
local instance transversal_fintype (T : H.RightTransversal) : Fintype (T : Set G) :=
  @Fintype.ofFinite (T : Set G) T.2.finite_right

/-- **The three-factor cochain formula.** Put \(t_1=r_T(t,g_1)\) and
\(t_2=r_T(t_1,g_2)\). For \(z:H^3\to A\),
\(L_T^3z(g_1,g_2,g_3)=\sum_t t^{-1}z(a_T(t,g_1),a_T(t_1,g_2),a_T(t_2,g_3))\).

Source: derived here.
-/
def corestrictionCochainThree (A : Rep k G) (T : H.RightTransversal) :
    (H × H × H → A) →ₗ[k] (G × G × G → A) where
  toFun z g := ∑ t : (T : Set G), A.ρ (t : G)⁻¹
    (z (T.schreierFactor t g.1,
      T.schreierFactor (T.schreierRep t g.1) g.2.1,
      T.schreierFactor (T.schreierRep (T.schreierRep t g.1) g.2.1) g.2.2))
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [Finset.smul_sum]

/-- **The degree-three reader.** Each summand uses the same original
representative followed by its two successive Schreier updates:
\(L_T^3z(g_1,g_2,g_3)=\sum_t t^{-1}z(a_0,a_1,a_2)\), with
\(a_0=a_T(t,g_1)\), \(a_1=a_T(r_T(t,g_1),g_2)\) and
\(a_2=a_T(r_T(r_T(t,g_1),g_2),g_3)\).

Source: derived here.
-/
@[simp]
theorem corestrictionCochainThree_apply (A : Rep k G) (T : H.RightTransversal)
    (f : H × H × H → A) (g₁ g₂ g₃ : G) :
    corestrictionCochainThree A T f (g₁, g₂, g₃) =
      ∑ t : (T : Set G), A.ρ (t : G)⁻¹
        (f (T.schreierFactor t g₁,
          T.schreierFactor (T.schreierRep t g₁) g₂,
          T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃)) := rfl

/-- **The degree-two differential summand.** The Schreier product and
representative identities carry the four terms of \(d^2z\), including
the original leading action and alternating signs:
\[
t^{-1}d^2z(a_0,a_1,a_2)=g_1r_T(t,g_1)^{-1}z(a_1,a_2)
-t^{-1}z(a_{01},a_{(01)2})+t^{-1}z(a_0,a_{12})-t^{-1}z(a_0,a_1).
\]
Here each subscript denotes the corresponding successive Schreier factor,
and \(01\) or \(12\) denotes multiplication of those adjacent inputs.

Source: derived here.
-/
theorem corestrictionCochainThree_d₂₃_term (A : Rep k G) (T : H.RightTransversal)
    (f : H × H → A) (t : (T : Set G)) (g₁ g₂ g₃ : G) :
    A.ρ (t : G)⁻¹ ((d₂₃ (res H.subtype A)).hom f
      (T.schreierFactor t g₁, T.schreierFactor (T.schreierRep t g₁) g₂,
        T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃)) =
      A.ρ (g₁ * (T.schreierRep t g₁ : G)⁻¹)
        (f (T.schreierFactor (T.schreierRep t g₁) g₂,
          T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃)) -
      A.ρ (t : G)⁻¹ (f (T.schreierFactor t (g₁ * g₂),
        T.schreierFactor (T.schreierRep t (g₁ * g₂)) g₃)) +
      A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₁,
        T.schreierFactor (T.schreierRep t g₁) (g₂ * g₃))) -
      A.ρ (t : G)⁻¹ (f (T.schreierFactor t g₁,
        T.schreierFactor (T.schreierRep t g₁) g₂)) := by
  change A.ρ (t : G)⁻¹
      (A.ρ (T.schreierFactor t g₁ : G)
          (f (T.schreierFactor (T.schreierRep t g₁) g₂,
            T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃)) -
        f (T.schreierFactor t g₁ * T.schreierFactor (T.schreierRep t g₁) g₂,
          T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃) +
        f (T.schreierFactor t g₁, T.schreierFactor (T.schreierRep t g₁) g₂ *
          T.schreierFactor (T.schreierRep (T.schreierRep t g₁) g₂) g₃) -
        f (T.schreierFactor t g₁, T.schreierFactor (T.schreierRep t g₁) g₂)) = _
  rw [map_sub, map_add, map_sub, ← mul_apply_eq_comp, ← map_mul,
    T.inv_mul_schreierFactor, T.schreierFactor_mul, T.schreierRep_mul,
    T.schreierFactor_mul]

/-- **Transfer commutes with the degree-two differential.** For any
\(z:H^2\to A\), \(L_T^3(d^2z)=d^2(L_T^2z)\).

Source: derived here.
-/
theorem corestrictionCochainThree_d₂₃ (A : Rep k G) (T : H.RightTransversal)
    (f : H × H → A) :
    corestrictionCochainThree A T ((d₂₃ (res H.subtype A)).hom f) =
      (d₂₃ A).hom (corestrictionCochainTwo A T f) := by
  funext g
  rcases g with ⟨g₁, g₂, g₃⟩
  rw [corestrictionCochainThree_apply]
  simp_rw [corestrictionCochainThree_d₂₃_term]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_rho_mul_schreierRep_inv_twoFactor]
  rfl

/-- **The third cochain term is coefficient-natural.** For
\(\phi:A\to A\prime\), \(\phi L_T^{3,A}z=L_T^{3,A\prime}(\phi z)\).

Source: derived here.
-/
theorem corestrictionCochainThree_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T : H.RightTransversal) (f : H × H × H → A) (g₁ g₂ g₃ : G) :
    φ.hom (corestrictionCochainThree A T f (g₁, g₂, g₃)) =
      corestrictionCochainThree A' T (fun h => φ.hom (f h)) (g₁, g₂, g₃) := by
  rw [corestrictionCochainThree_apply, corestrictionCochainThree_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => hom_comm_apply φ _ _

/-- **The genuine degree-two short-complex transfer.** The native
three components are \(L_T^1,L_T^2,L_T^3\), with their actual
\(d^1,d^2\) commutative squares.

Source: derived here.
-/
def schreierTransferShortComplexH2 (A : Rep k G) (T : H.RightTransversal) :
    shortComplexH2 (res H.subtype A) ⟶ shortComplexH2 A where
  τ₁ := ModuleCat.ofHom (corestrictionCochainOne A T)
  τ₂ := ModuleCat.ofHom (corestrictionCochainTwo A T)
  τ₃ := ModuleCat.ofHom (corestrictionCochainThree A T)
  comm₁₂ := by ext f; exact (corestrictionCochainTwo_d₁₂ A T f).symm
  comm₂₃ := by ext f; exact (corestrictionCochainThree_d₂₃ A T f).symm

/-- **Native degree-two cycles are the existing transferred cocycles.**
The canonical cycle map is \(L_T^2|_{Z^2}\).

Source: derived here.
-/
theorem schreierTransferShortComplexH2_cycles (A : Rep k G) (T : H.RightTransversal) :
    ShortComplex.cyclesMap' (schreierTransferShortComplexH2 A T)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 A).moduleCatLeftHomologyData =
      ModuleCat.ofHom (corestrictionCocyclesTwo A T) := by
  apply (cancel_mono (shortComplexH2 A).moduleCatLeftHomologyData.i).1
  rw [ShortComplex.cyclesMap'_i]
  ext f
  rfl

/-- **The degree-two short-complex transfer is coefficient-natural.**
All three native terms \(L_T^1,L_T^2,L_T^3\) commute with a
\(G\)-equivariant coefficient map \(\phi:A\to A\prime\).

Source: derived here.
-/
theorem schreierTransferShortComplexH2_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T : H.RightTransversal) :
    mapShortComplexH2 (MonoidHom.id H) ((resFunctor H.subtype).map φ) ≫
        schreierTransferShortComplexH2 A' T =
      schreierTransferShortComplexH2 A T ≫ mapShortComplexH2 (MonoidHom.id G) φ := by
  apply ShortComplex.Hom.ext
  · ext f
    funext g
    exact (corestrictionCochainOne_coefficient φ T f g).symm
  · ext f
    funext g
    exact (corestrictionCochainTwo_coefficient φ T f g.1 g.2).symm
  · ext f
    funext g
    exact (corestrictionCochainThree_coefficient φ T f g.1 g.2.1 g.2.2).symm

/-- **The degree-two native homology coefficient square commutes.**
Functorial left homology retains the original coefficient and
Schreier transfer maps in both orders:
\(D_H;H^2(\mathcal T_{A\prime})=H^2(\mathcal T_A);D_G\), where
\(D_H,D_G\) are the native coefficient maps induced by \(\phi\).

Source: derived here.
-/
theorem schreierTransferShortComplexH2_leftHomology_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T : H.RightTransversal) :
    ShortComplex.leftHomologyMap'
        (mapShortComplexH2 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A' T)
        (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData
        (shortComplexH2 A').moduleCatLeftHomologyData =
    ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 A).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (mapShortComplexH2 (MonoidHom.id G) φ)
        (shortComplexH2 A).moduleCatLeftHomologyData
        (shortComplexH2 A').moduleCatLeftHomologyData := by
  rw [← ShortComplex.leftHomologyMap'_comp _ _
      (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData
      (shortComplexH2 A').moduleCatLeftHomologyData,
    ← ShortComplex.leftHomologyMap'_comp _ _
      (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH2 A).moduleCatLeftHomologyData
      (shortComplexH2 A').moduleCatLeftHomologyData,
    schreierTransferShortComplexH2_coefficient]

section Corestriction
variable [DecidableRel (QuotientGroup.rightRel H)]

/-- **The native degree-two homology map is the original corestriction.**
Through the native charts \(\eta_H,\eta_G\),
\(\eta_H;H^2(\mathcal T_T)=\operatorname{cor}_H^G;\eta_G\).

Source: derived here.
-/
theorem schreierTransferShortComplexH2_homology (A : Rep k G) (T : H.RightTransversal) :
    (H2Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T)
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 A).moduleCatLeftHomologyData =
      cor H A 2 ≫ (H2Iso A).hom := by
  have hπ (B : Rep k G) :
      H2π B ≫ (H2Iso B).hom = (shortComplexH2 B).moduleCatLeftHomologyData.π := by
    rw [H2π, Category.assoc, π_comp_H2Iso_hom, Iso.inv_hom_id_assoc]
  have hπH : H2π (res H.subtype A) ≫ (H2Iso (res H.subtype A)).hom =
      (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData.π := by
    rw [H2π, Category.assoc, π_comp_H2Iso_hom, Iso.inv_hom_id_assoc]
  have hclass : H2π (res H.subtype A) ≫ cor H A 2 =
      ModuleCat.ofHom (corestrictionCocyclesTwo A T) ≫ H2π A := by
    ext f
    exact cor_H2π_rightTransversal A T f
  apply (cancel_epi (H2π (res H.subtype A))).1
  calc
    H2π (res H.subtype A) ≫ (H2Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T)
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 A).moduleCatLeftHomologyData =
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData.π ≫
          ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T)
            (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
            (shortComplexH2 A).moduleCatLeftHomologyData := by
      rw [← Category.assoc, hπH]
    _ = ModuleCat.ofHom (corestrictionCocyclesTwo A T) ≫
        (shortComplexH2 A).moduleCatLeftHomologyData.π := by
      rw [ShortComplex.leftHomologyπ_naturality', schreierTransferShortComplexH2_cycles]
    _ = ModuleCat.ofHom (corestrictionCocyclesTwo A T) ≫ H2π A ≫ (H2Iso A).hom := by
      rw [hπ]
    _ = H2π (res H.subtype A) ≫ cor H A 2 ≫ (H2Iso A).hom := by
      rw [← Category.assoc, ← hclass, Category.assoc]

end Corestriction
end groupCohomology
