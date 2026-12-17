/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplexFiniteSum
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitDegreeThree
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitNaturality

/-!
# **short-complex maps of the Schreier orbit summands**

For \(H\le G\) of finite index and \(K\le G\), the original norm and
cochain formulas on an orbit \(\omega\in T/K\) give maps of
the short complexes computing \(H^1\) and \(H^2\). Summing these maps is
the transfer short-complex map followed by restriction.
The equality already holds before taking cycles or homology.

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

/-- **The orbit map of the degree-one short complex.** Its
components are \((N_\omega,L^1_\omega,L^2_\omega)\), with source
\(A|_H\xrightarrow{d^0}C^1(H,A)\xrightarrow{d^1}C^2(H,A)\)
and the corresponding target for \(A|_K\).

Source: derived here.
-/
def schreierOrbitShortComplexH1 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    shortComplexH1 (res H.subtype A) ⟶ shortComplexH1 (res K.subtype A) where
  τ₁ := ModuleCat.ofHom (schreierOrbitZero A K T ω)
  τ₂ := ModuleCat.ofHom (schreierOrbitCochainOne A K T ω)
  τ₃ := ModuleCat.ofHom (schreierOrbitCochainTwo A K T ω)
  comm₁₂ := by ext x; exact (schreierOrbitCochainOne_d₀₁ A K T ω x).symm
  comm₂₃ := by ext f; exact (schreierOrbitCochainTwo_d₁₂ A K T ω f).symm

/-- **The orbit map of the degree-two short complex.** Its
components \((L^1_\omega,L^2_\omega,L^3_\omega)\) intertwine
\(C^1(H,A)\xrightarrow{d^1}C^2(H,A)\xrightarrow{d^2}C^3(H,A)\)
with the original complex for \(K\).

Source: derived here.
-/
def schreierOrbitShortComplexH2 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    shortComplexH2 (res H.subtype A) ⟶ shortComplexH2 (res K.subtype A) where
  τ₁ := ModuleCat.ofHom (schreierOrbitCochainOne A K T ω)
  τ₂ := ModuleCat.ofHom (schreierOrbitCochainTwo A K T ω)
  τ₃ := ModuleCat.ofHom (schreierOrbitCochainThree A K T ω)
  comm₁₂ := by ext f; exact (schreierOrbitCochainTwo_d₁₂ A K T ω f).symm
  comm₂₃ := by ext f; exact (schreierOrbitCochainThree_d₂₃ A K T ω f).symm

/-- **The degree-one orbit maps are coefficient-natural.** For
\(\phi:A\to A'\), applying \(\phi\) on the source and then the orbit map
equals the orbit map followed by \(\phi\) on the target complex.

Source: derived here.
-/
theorem schreierOrbitShortComplexH1_coefficient {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    mapShortComplexH1 (MonoidHom.id H) ((resFunctor H.subtype).map φ) ≫
        schreierOrbitShortComplexH1 A' K T ω =
      schreierOrbitShortComplexH1 A K T ω ≫
        mapShortComplexH1 (MonoidHom.id K) ((resFunctor K.subtype).map φ) := by
  apply ShortComplex.Hom.ext
  · ext x
    exact (schreierOrbitZero_coefficient φ K T ω x).symm
  · ext f
    funext g
    exact (schreierOrbitCochainOne_coefficient φ K T ω f g).symm
  · ext f
    funext p
    exact (schreierOrbitCochainTwo_coefficient φ K T ω f p.1 p.2).symm

/-- **The degree-two orbit maps are coefficient-natural.** The same
coefficient square holds for \((L^1_\omega,L^2_\omega,L^3_\omega)\).

Source: derived here.
-/
theorem schreierOrbitShortComplexH2_coefficient {A A' : Rep k G} (φ : A ⟶ A')
    (K : Subgroup G) (T : H.RightTransversal) [H.FiniteIndex]
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    mapShortComplexH2 (MonoidHom.id H) ((resFunctor H.subtype).map φ) ≫
        schreierOrbitShortComplexH2 A' K T ω =
      schreierOrbitShortComplexH2 A K T ω ≫
        mapShortComplexH2 (MonoidHom.id K) ((resFunctor K.subtype).map φ) := by
  apply ShortComplex.Hom.ext
  · ext f
    funext g
    exact (schreierOrbitCochainOne_coefficient φ K T ω f g).symm
  · ext f
    funext p
    exact (schreierOrbitCochainTwo_coefficient φ K T ω f p.1 p.2).symm
  · ext f
    funext p
    exact (schreierOrbitCochainThree_coefficient φ K T ω f p.1 p.2.1 p.2.2).symm

/-- **The degree-one short-complex sum is the original restricted transfer.**
The equality \(\sum_\omega\mathcal T^1_\omega
=\mathcal T^1_T;\operatorname{res}_K\) retains all three components.

Source: derived here.
-/
theorem sum_schreierOrbitShortComplexH1 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitShortComplexH1 A K T ω) =
      schreierTransferShortComplexH1 A T ≫
        mapShortComplexH1 K.subtype (𝟙 (res K.subtype A)) := by
  apply ShortComplex.Hom.ext
  · rw [ShortComplex.finite_sum_τ₁]
    ext x
    simpa [schreierOrbitShortComplexH1, schreierTransferShortComplexH1] using
      sum_schreierOrbitZero_apply A K T x
  · rw [ShortComplex.finite_sum_τ₂]
    ext f g
    simpa [schreierOrbitShortComplexH1, schreierTransferShortComplexH1] using
      sum_schreierOrbitCochainOne_apply A K T f g
  · rw [ShortComplex.finite_sum_τ₃]
    ext f p
    simpa [schreierOrbitShortComplexH1, schreierTransferShortComplexH1] using
      sum_schreierOrbitCochainTwo_apply A K T f p.1 p.2

/-- **The degree-two short-complex sum is the same restricted transfer.**
The equality \(\sum_\omega\mathcal T^2_\omega
=\mathcal T^2_T;\operatorname{res}_K\) includes the original third differential.

Source: derived here.
-/
theorem sum_schreierOrbitShortComplexH2 (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      schreierOrbitShortComplexH2 A K T ω) =
      schreierTransferShortComplexH2 A T ≫
        mapShortComplexH2 K.subtype (𝟙 (res K.subtype A)) := by
  apply ShortComplex.Hom.ext
  · rw [ShortComplex.finite_sum_τ₁]
    ext f g
    simpa [schreierOrbitShortComplexH2, schreierTransferShortComplexH2] using
      sum_schreierOrbitCochainOne_apply A K T f g
  · rw [ShortComplex.finite_sum_τ₂]
    ext f p
    simpa [schreierOrbitShortComplexH2, schreierTransferShortComplexH2] using
      sum_schreierOrbitCochainTwo_apply A K T f p.1 p.2
  · rw [ShortComplex.finite_sum_τ₃]
    ext f p
    simpa [schreierOrbitShortComplexH2, schreierTransferShortComplexH2] using
      sum_schreierOrbitCochainThree_apply A K T f p.1 p.2.1 p.2.2

/-- **The degree-one homology maps sum before choosing class charts.**
For the original module-category data, \(\sum_\omega H(\mathcal T^1_\omega)
=H(\mathcal T^1_T;\operatorname{res}_K)\).

Source: derived here.
-/
theorem sum_schreierOrbitShortComplexH1_leftHomology (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH1 A K T ω)
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData) =
      ShortComplex.leftHomologyMap' (schreierTransferShortComplexH1 A T ≫
        mapShortComplexH1 K.subtype (𝟙 (res K.subtype A)))
        (shortComplexH1 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH1 (res K.subtype A)).moduleCatLeftHomologyData := by
  rw [← ShortComplex.finite_sum_leftHomologyMap', sum_schreierOrbitShortComplexH1]

/-- **The degree-two homology maps have the same finite decomposition.**
For the original data, \(\sum_\omega H(\mathcal T^2_\omega)
=H(\mathcal T^2_T;\operatorname{res}_K)\).

Source: derived here.
-/
theorem sum_schreierOrbitShortComplexH2_leftHomology (A : Rep k G) (K : Subgroup G)
    (T : H.RightTransversal) [H.FiniteIndex] :
    (∑ ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G),
      ShortComplex.leftHomologyMap' (schreierOrbitShortComplexH2 A K T ω)
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData) =
      ShortComplex.leftHomologyMap' (schreierTransferShortComplexH2 A T ≫
        mapShortComplexH2 K.subtype (𝟙 (res K.subtype A)))
        (shortComplexH2 (res H.subtype A)).moduleCatLeftHomologyData
        (shortComplexH2 (res K.subtype A)).moduleCatLeftHomologyData := by
  rw [← ShortComplex.finite_sum_leftHomologyMap', sum_schreierOrbitShortComplexH2]

end groupCohomology
