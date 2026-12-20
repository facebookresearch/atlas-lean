/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferNaturality
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# **The native short-complex map of Schreier transfer**

The norm and degree-one/two cochain transfers form a morphism between the
actual short complexes \(A\to C^1(H,A|_H)\to C^2(H,A|_H)\) and
\(A\to C^1(G,A)\to C^2(G,A)\). Its native cycle map is the original
cocycle transfer. The native left-homology map, through the existing
\(H^1\) charts, is Main's finite-index corestriction.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G} [H.FiniteIndex]

/-- **Transfer is a native short-complex morphism.** For \(A\) and
\(T\), the three components are \(N_T,L_T^1,L_T^2\). Their squares
commute with the actual group-cochain differentials.

Source: derived here.
-/
def schreierTransferShortComplexH1 (A : Rep k G) (T : H.RightTransversal) :
    shortComplexH1 (res H.subtype A) ⟶ shortComplexH1 A where
  τ₁ := ModuleCat.ofHom (corestrictionZero A T)
  τ₂ := ModuleCat.ofHom (corestrictionCochainOne A T)
  τ₃ := ModuleCat.ofHom (corestrictionCochainTwo A T)
  comm₁₂ := by
    ext x
    exact (corestrictionCochainOne_d₀₁ A T x).symm
  comm₂₃ := by
    ext f
    exact (corestrictionCochainTwo_d₁₂ A T f).symm

/-- **The first native component is the norm.** For \(x\in A\),
\((\mathcal T_T)_0(x)=N_T(x)\).

Source: derived here.
-/
@[simp]
theorem schreierTransferShortComplexH1_τ₁ (A : Rep k G) (T : H.RightTransversal) :
    (schreierTransferShortComplexH1 A T).τ₁ = ModuleCat.ofHom (corestrictionZero A T) := rfl

/-- **The middle native component is one-cochain transfer.** The map
\((\mathcal T_T)_1\) is \(L_T^1\).

Source: derived here.
-/
@[simp]
theorem schreierTransferShortComplexH1_τ₂ (A : Rep k G) (T : H.RightTransversal) :
    (schreierTransferShortComplexH1 A T).τ₂ =
      ModuleCat.ofHom (corestrictionCochainOne A T) := rfl

/-- **The last native component is two-cochain transfer.** The map
\((\mathcal T_T)_2\) is \(L_T^2\).

Source: derived here.
-/
@[simp]
theorem schreierTransferShortComplexH1_τ₃ (A : Rep k G) (T : H.RightTransversal) :
    (schreierTransferShortComplexH1 A T).τ₃ =
      ModuleCat.ofHom (corestrictionCochainTwo A T) := rfl

/-- **Native cycle transport is the original cocycle transfer.** With
the native module-category homology data, \(Z(\mathcal T_T)=L_T^1|_{Z^1}\).

Source: derived here.
-/
theorem schreierTransferShortComplexH1_cycles (A : Rep k G) (T : H.RightTransversal) :
    ShortComplex.cyclesMap' (schreierTransferShortComplexH1 A T)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 A).moduleCatLeftHomologyData =
      ModuleCat.ofHom (corestrictionCocyclesOne A T) := by
  apply (cancel_mono (shortComplexH1 A).moduleCatLeftHomologyData.i).1
  rw [ShortComplex.cyclesMap'_i]
  ext f
  rfl

/-- **Coefficient transformations commute before taking homology.** For
\(\phi:A\to A\prime\), the native coefficient maps and the actual
Schreier short-complex map form a commuting square in all three terms.

Source: derived here.
-/
theorem schreierTransferShortComplexH1_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T : H.RightTransversal) :
    mapShortComplexH1 (MonoidHom.id H) ((resFunctor H.subtype).map φ) ≫
        schreierTransferShortComplexH1 A' T =
      schreierTransferShortComplexH1 A T ≫ mapShortComplexH1 (MonoidHom.id G) φ := by
  apply ShortComplex.Hom.ext
  · ext x
    exact (corestrictionZero_coefficient φ T x).symm
  · ext f
    funext g
    exact (corestrictionCochainOne_coefficient φ T f g).symm
  · ext f
    funext g
    exact (corestrictionCochainTwo_coefficient φ T f g.1 g.2).symm

/-- **Coefficient naturality persists in native left homology.** The
coefficient and transfer squares induce the same two maps between the
actual degree-one module-category homology objects. Writing \(D_H,D_G\)
for the induced coefficient maps, \(D_H;H^1(\mathcal T_{A\prime})
=H^1(\mathcal T_A);D_G\).

Source: derived here.
-/
theorem schreierTransferShortComplexH1_leftHomology_coefficient {A A' : Rep k G}
    (φ : A ⟶ A') (T : H.RightTransversal) :
    ShortComplex.leftHomologyMap'
        (mapShortComplexH1 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A' T)
        (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData
        (shortComplexH1 A').moduleCatLeftHomologyData =
    ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 A).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (mapShortComplexH1 (MonoidHom.id G) φ)
        (shortComplexH1 A).moduleCatLeftHomologyData
        (shortComplexH1 A').moduleCatLeftHomologyData := by
  rw [← ShortComplex.leftHomologyMap'_comp _ _
      (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData
      (shortComplexH1 A').moduleCatLeftHomologyData,
    ← ShortComplex.leftHomologyMap'_comp _ _
      (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH1 A).moduleCatLeftHomologyData
      (shortComplexH1 A').moduleCatLeftHomologyData,
    schreierTransferShortComplexH1_coefficient]

section Corestriction
variable [DecidableRel (QuotientGroup.rightRel H)]

/-- **The native left-homology map is finite-index corestriction.**
Through the existing \(H^1\) charts \(\eta_H,\eta_G\),
\(\eta_H;H^1(\mathcal T_T)=\operatorname{cor}_H^G;\eta_G\).
The isomorphisms are native homology charts, not supplied outcomes.

Source: derived here.
-/
theorem schreierTransferShortComplexH1_homology (A : Rep k G) (T : H.RightTransversal) :
    (H1Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 A).moduleCatLeftHomologyData =
      cor H A 1 ≫ (H1Iso A).hom := by
  have hπ (B : Rep k G) :
      H1π B ≫ (H1Iso B).hom = (shortComplexH1 B).moduleCatLeftHomologyData.π := by
    rw [H1π, Category.assoc, π_comp_H1Iso_hom, Iso.inv_hom_id_assoc]
  have hπH : H1π (res H.subtype A) ≫ (H1Iso (res H.subtype A)).hom =
      (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData.π := by
    rw [H1π, Category.assoc, π_comp_H1Iso_hom, Iso.inv_hom_id_assoc]
  have hclass : H1π (res H.subtype A) ≫ cor H A 1 =
      ModuleCat.ofHom (corestrictionCocyclesOne A T) ≫ H1π A := by
    ext f
    exact cor_H1π_rightTransversal A T f
  apply (cancel_epi (H1π (res H.subtype A))).1
  calc
    H1π (res H.subtype A) ≫ (H1Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 A).moduleCatLeftHomologyData =
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData.π ≫
          ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
            (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
            (shortComplexH1 A).moduleCatLeftHomologyData := by
      rw [← Category.assoc, hπH]
    _ = ModuleCat.ofHom (corestrictionCocyclesOne A T) ≫
        (shortComplexH1 A).moduleCatLeftHomologyData.π := by
      rw [ShortComplex.leftHomologyπ_naturality', schreierTransferShortComplexH1_cycles]
    _ = ModuleCat.ofHom (corestrictionCocyclesOne A T) ≫ H1π A ≫ (H1Iso A).hom := by
      rw [hπ]
    _ = H1π (res H.subtype A) ≫ cor H A 1 ≫ (H1Iso A).hom := by
      rw [← Category.assoc, ← hclass, Category.assoc]

end Corestriction
end groupCohomology
