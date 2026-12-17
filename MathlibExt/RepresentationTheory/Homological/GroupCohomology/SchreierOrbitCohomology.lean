/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitShortComplex
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.ShortComplexHomologyMaps

/-!
# **cohomology maps of the original transfer orbits**

Let \(H\le G\) have finite index, \(T\) be a right transversal, and \(K\le G\).
Each orbit \(\omega\in T/K\) gives a map
\(H^n(H,A|_H)\to H^n(K,A|_K)\) for \(n=1,2\), using the short-complex homology charts. Their
finite sum is
\(\operatorname{cor}_H^G;\operatorname{res}_K^G\), with the existing corestriction and restriction
maps. Coefficient morphisms commute with
each individual orbit contribution.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

attribute [local instance] schreierOrbitTransversalFintype
  schreierOrbitQuotientFintype schreierOrbitFintype

/-- **The degree-one contribution of a orbit.** For
\(\omega\in T/K\), the original orbit short-complex map gives
\(M^1_\omega=\eta^1_H;H(\mathcal T^1_\omega);(\eta^1_K)^{-1}\).

Source: derived here.
-/
def schreierOrbitH1 (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    H1 (res H.subtype A) ⟶ H1 (res K.subtype A) :=
  (H1Iso (res H.subtype A)).hom ≫
    ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A K T ω)
      (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
        (H1Iso (res K.subtype A)).inv

/-- **The degree-two contribution uses the same charts.** For
\(\omega\in T/K\), put
\(M^2_\omega=\eta^2_H;H(\mathcal T^2_\omega);(\eta^2_K)^{-1}\).

Source: derived here.
-/
def schreierOrbitH2 (A : Rep k G) (K : Subgroup G) (T : H.RightTransversal)
    [H.FiniteIndex] (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    H2 (res H.subtype A) ⟶ H2 (res K.subtype A) :=
  (H2Iso (res H.subtype A)).hom ≫
    ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A K T ω)
      (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
      (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
        (H2Iso (res K.subtype A)).inv

/-- **Degree-one classes are read by the original orbit cycle map.**
The projection equation is
\(\pi^1_H;M^1_\omega=Z(\mathcal T^1_\omega);\pi^1_K\).

Source: derived here.
-/
@[reassoc, elementwise (attr := simp)]
theorem H1π_comp_schreierOrbit (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    H1π (res H.subtype A) ≫ schreierOrbitH1 A K T ω =
      ShortComplex.cyclesMap' (schreierOrbitShortComplexH1 A K T ω)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
          H1π (res K.subtype A) :=
  H1π_comp_shortComplexHomology _ _ _

/-- **Degree-two classes have the same original projection equation.**
The cycle map satisfies
\(\pi^2_H;M^2_\omega=Z(\mathcal T^2_\omega);\pi^2_K\).

Source: derived here.
-/
@[reassoc, elementwise (attr := simp)]
theorem H2π_comp_schreierOrbit (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    H2π (res H.subtype A) ≫ schreierOrbitH2 A K T ω =
      ShortComplex.cyclesMap' (schreierOrbitShortComplexH2 A K T ω)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
          H2π (res K.subtype A) :=
  H2π_comp_shortComplexHomology _ _ _

/-- **The degree-one cycle map has the original orbit cochain.**
For \(z\in Z^1(H,A|_H)\), the underlying function of
\(Z(\mathcal T^1_\omega)(z)\) is exactly \(L^1_\omega(z)\).

Source: derived here.
-/
@[simp]
theorem schreierOrbitCyclesOne_coe (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (z : cocycles₁ (res H.subtype A)) :
    (ShortComplex.cyclesMap' (schreierOrbitShortComplexH1 A K T ω)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData z : K → A) =
      schreierOrbitCochainOne A K T ω z := by
  exact congrArg (fun f => f.hom z) (ShortComplex.cyclesMap'_i
    (schreierOrbitShortComplexH1 A K T ω)
    (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
    (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData)

/-- **The degree-two cycle map has both original orbit factors.**
For \(z\in Z^2(H,A|_H)\), the underlying binary cochain of
\(Z(\mathcal T^2_\omega)(z)\) is \(L^2_\omega(z)\).

Source: derived here.
-/
@[simp]
theorem schreierOrbitCyclesTwo_coe (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G))
    (z : cocycles₂ (res H.subtype A)) :
    (ShortComplex.cyclesMap' (schreierOrbitShortComplexH2 A K T ω)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData z : K × K → A) =
      schreierOrbitCochainTwo A K T ω z := by
  exact congrArg (fun f => f.hom z) (ShortComplex.cyclesMap'_i
    (schreierOrbitShortComplexH2 A K T ω)
    (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
    (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData)

/-- **The degree-one orbit sum is corestriction followed by restriction.**
The genuine finite decomposition is
\(\sum_{\omega\in T/K}M^1_\omega
=\operatorname{cor}_H^G;\operatorname{res}_K^G\).

Source: derived here.
-/
theorem sum_schreierOrbitH1 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G), schreierOrbitH1 A K T ω) =
      cor H A 1 ≫ map K.subtype (𝟙 (res K.subtype A)) 1 := by
  classical
  calc
    _ = (H1Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T)
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 A).moduleCatLeftHomologyData ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH1 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H1Iso (res K.subtype A)).inv := by
      simp only [schreierOrbitH1]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
        sum_schreierOrbitShortComplexH1_leftHomology,
        ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData]
      simp only [Category.assoc]
    _ = cor H A 1 ≫ (H1Iso A).hom ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH1 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H1Iso (res K.subtype A)).inv := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ShortComplex.leftHomologyMap'
          (mapShortComplexH1 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H1Iso (res K.subtype A)).inv)
        (schreierTransferShortComplexH1_homology A T)
    _ = _ := by
      rw [mapShortComplexH1_homology_assoc]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The degree-two orbit sum is the same composite.**
The original second-cohomology objects satisfy
\(\sum_{\omega\in T/K}M^2_\omega
=\operatorname{cor}_H^G;\operatorname{res}_K^G\).

Source: derived here.
-/
theorem sum_schreierOrbitH2 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G), schreierOrbitH2 A K T ω) =
      cor H A 2 ≫ map K.subtype (𝟙 (res K.subtype A)) 2 := by
  classical
  calc
    _ = (H2Iso (res H.subtype A)).hom ≫
        ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T)
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 A).moduleCatLeftHomologyData ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH2 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H2Iso (res K.subtype A)).inv := by
      simp only [schreierOrbitH2]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
        sum_schreierOrbitShortComplexH2_leftHomology,
        ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData]
      simp only [Category.assoc]
    _ = cor H A 2 ≫ (H2Iso A).hom ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH2 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H2Iso (res K.subtype A)).inv := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ShortComplex.leftHomologyMap'
          (mapShortComplexH2 K.subtype (𝟙 (res K.subtype A)))
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
            (H2Iso (res K.subtype A)).inv)
        (schreierTransferShortComplexH2_homology A T)
    _ = _ := by
      rw [mapShortComplexH2_homology_assoc]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Coefficient naturality of the degree-one orbit map.** For
\(\phi:A\to A'\), the square is
\(H^1(\phi|_H);M^{1,A'}_\omega=M^{1,A}_\omega;H^1(\phi|_K)\).

Source: derived here.
-/
theorem schreierOrbitH1_coefficient {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map φ) 1 ≫
        schreierOrbitH1 A' K T ω =
      schreierOrbitH1 A K T ω ≫ map (MonoidHom.id K) ((resFunctor K.subtype).map φ) 1 := by
  have hH : (H1Iso (res H.subtype A)).inv ≫
      map (MonoidHom.id H) ((resFunctor H.subtype).map φ) 1 ≫
        (H1Iso (res H.subtype A')).hom =
      ShortComplex.leftHomologyMap'
        (mapShortComplexH1 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData := by
    rw [← mapShortComplexH1_homology, Iso.inv_hom_id_assoc]
  have hK : (H1Iso (res K.subtype A)).inv ≫
      map (MonoidHom.id K) ((resFunctor K.subtype).map φ) 1 ≫
        (H1Iso (res K.subtype A')).hom =
      ShortComplex.leftHomologyMap'
        (mapShortComplexH1 (MonoidHom.id K) ((resFunctor K.subtype).map φ))
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData := by
    rw [← mapShortComplexH1_homology, Iso.inv_hom_id_assoc]
  apply (cancel_epi (H1Iso (res H.subtype A)).inv).1
  apply (cancel_mono (H1Iso (res K.subtype A')).hom).1
  simp only [schreierOrbitH1, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  calc
    _ = ShortComplex.leftHomologyMap'
        (mapShortComplexH1 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A' K T ω)
        (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A' K T ω)
          (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData) hH
    _ = ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A K T ω)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap'
        (mapShortComplexH1 (MonoidHom.id K) ((resFunctor K.subtype).map φ))
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData := by
      rw [← ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 (res H.subtype A')).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData,
        schreierOrbitShortComplexH1_coefficient,
        ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A')).moduleCatLeftHomologyData]
    _ = _ := by
      simpa only [Category.assoc] using (congrArg
        (fun f => ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A K T ω)
          (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData ≫ f) hK).symm

/-- **Coefficient naturality of the degree-two orbit map.** For
\(\phi:A\to A'\), the square is
\(H^2(\phi|_H);M^{2,A'}_\omega=M^{2,A}_\omega;H^2(\phi|_K)\).

Source: derived here.
-/
theorem schreierOrbitH2_coefficient {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map φ) 2 ≫
        schreierOrbitH2 A' K T ω =
      schreierOrbitH2 A K T ω ≫ map (MonoidHom.id K) ((resFunctor K.subtype).map φ) 2 := by
  have hH : (H2Iso (res H.subtype A)).inv ≫
      map (MonoidHom.id H) ((resFunctor H.subtype).map φ) 2 ≫
        (H2Iso (res H.subtype A')).hom =
      ShortComplex.leftHomologyMap'
        (mapShortComplexH2 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData := by
    rw [← mapShortComplexH2_homology, Iso.inv_hom_id_assoc]
  have hK : (H2Iso (res K.subtype A)).inv ≫
      map (MonoidHom.id K) ((resFunctor K.subtype).map φ) 2 ≫
        (H2Iso (res K.subtype A')).hom =
      ShortComplex.leftHomologyMap'
        (mapShortComplexH2 (MonoidHom.id K) ((resFunctor K.subtype).map φ))
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData := by
    rw [← mapShortComplexH2_homology, Iso.inv_hom_id_assoc]
  apply (cancel_epi (H2Iso (res H.subtype A)).inv).1
  apply (cancel_mono (H2Iso (res K.subtype A')).hom).1
  simp only [schreierOrbitH2, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  calc
    _ = ShortComplex.leftHomologyMap'
        (mapShortComplexH2 (MonoidHom.id H) ((resFunctor H.subtype).map φ))
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A' K T ω)
        (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A' K T ω)
          (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData) hH
    _ = ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A K T ω)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫
      ShortComplex.leftHomologyMap'
        (mapShortComplexH2 (MonoidHom.id K) ((resFunctor K.subtype).map φ))
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData := by
      rw [← ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 (res H.subtype A')).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData,
        schreierOrbitShortComplexH2_coefficient,
        ShortComplex.leftHomologyMap'_comp _ _
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A')).moduleCatLeftHomologyData]
    _ = _ := by
      simpa only [Category.assoc] using (congrArg
        (fun f => ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A K T ω)
          (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
          (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData ≫ f) hK).symm


end groupCohomology
