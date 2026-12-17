/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# **low-degree class maps from short-complex morphisms**

An morphism of the short complexes computing \(H^1\) or \(H^2\)
induces a map of the original inhomogeneous cohomology objects through
the homology charts. Its value on a cocycle class is determined
by the cycle map. For a group/coefficient morphism, this recovers
the existing group-cohomology map.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G G' : Type u} [CommRing k] [Group G] [Group G']

/-- **The degree-one chart respects the original quotient projection.**
For \(A\), \(\pi^1_A;\eta^1_A=\pi_{\mathrm{sc},A}\), where
\(\eta^1_A\) is the short-complex homology chart.

Source: derived here.
-/
private theorem h1PiIso (A : Rep k G) :
    H1π A ≫ (H1Iso A).hom = (shortComplexH1 A).moduleCatLeftHomologyData.π := by
  rw [H1π, Category.assoc, π_comp_H1Iso_hom, Iso.inv_hom_id_assoc]

/-- **The degree-two chart respects the original quotient projection.**
For \(A\), \(\pi^2_A;\eta^2_A=\pi_{\mathrm{sc},A}\).

Source: derived here.
-/
private theorem h2PiIso (A : Rep k G) :
    H2π A ≫ (H2Iso A).hom = (shortComplexH2 A).moduleCatLeftHomologyData.π := by
  rw [H2π, Category.assoc, π_comp_H2Iso_hom, Iso.inv_hom_id_assoc]

/-- **An short-complex map reads degree-one classes by its cycle map.**
For \(\phi:\operatorname{sc}^1(A)\to\operatorname{sc}^1(B)\),
\(\pi^1_A;\eta^1_A;H(\phi);(\eta^1_B)^{-1}=Z(\phi);\pi^1_B\).
The two representations may have different groups.

Source: derived here.
-/
theorem H1π_comp_shortComplexHomology (A : Rep k G) (B : Rep k G')
    (φ : shortComplexH1 A ⟶ shortComplexH1 B) :
    H1π A ≫ (H1Iso A).hom ≫ ShortComplex.leftHomologyMap' φ
        (shortComplexH1 A).moduleCatLeftHomologyData
        (shortComplexH1 B).moduleCatLeftHomologyData ≫ (H1Iso B).inv =
      ShortComplex.cyclesMap' φ
        (shortComplexH1 A).moduleCatLeftHomologyData
        (shortComplexH1 B).moduleCatLeftHomologyData ≫ H1π B := by
  calc
    _ = (shortComplexH1 A).moduleCatLeftHomologyData.π ≫
        ShortComplex.leftHomologyMap' φ
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 B).moduleCatLeftHomologyData ≫ (H1Iso B).inv := by
      rw [← Category.assoc, h1PiIso]
    _ = ShortComplex.cyclesMap' φ
        (shortComplexH1 A).moduleCatLeftHomologyData
        (shortComplexH1 B).moduleCatLeftHomologyData ≫
          (shortComplexH1 B).moduleCatLeftHomologyData.π ≫ (H1Iso B).inv := by
      rw [← Category.assoc, ShortComplex.leftHomologyπ_naturality', Category.assoc]
    _ = _ := by
      rw [← h1PiIso B]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **An short-complex map reads degree-two classes by its cycle map.**
For \(\phi:\operatorname{sc}^2(A)\to\operatorname{sc}^2(B)\),
\(\pi^2_A;\eta^2_A;H(\phi);(\eta^2_B)^{-1}=Z(\phi);\pi^2_B\).

Source: derived here.
-/
theorem H2π_comp_shortComplexHomology (A : Rep k G) (B : Rep k G')
    (φ : shortComplexH2 A ⟶ shortComplexH2 B) :
    H2π A ≫ (H2Iso A).hom ≫ ShortComplex.leftHomologyMap' φ
        (shortComplexH2 A).moduleCatLeftHomologyData
        (shortComplexH2 B).moduleCatLeftHomologyData ≫ (H2Iso B).inv =
      ShortComplex.cyclesMap' φ
        (shortComplexH2 A).moduleCatLeftHomologyData
        (shortComplexH2 B).moduleCatLeftHomologyData ≫ H2π B := by
  calc
    _ = (shortComplexH2 A).moduleCatLeftHomologyData.π ≫
        ShortComplex.leftHomologyMap' φ
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 B).moduleCatLeftHomologyData ≫ (H2Iso B).inv := by
      rw [← Category.assoc, h2PiIso]
    _ = ShortComplex.cyclesMap' φ
        (shortComplexH2 A).moduleCatLeftHomologyData
        (shortComplexH2 B).moduleCatLeftHomologyData ≫
          (shortComplexH2 B).moduleCatLeftHomologyData.π ≫ (H2Iso B).inv := by
      rw [← Category.assoc, ShortComplex.leftHomologyπ_naturality', Category.assoc]
    _ = _ := by
      rw [← h2PiIso B]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The degree-one map agrees with its short-complex homology map.**
For \(f:G'\to G\) and \(\psi:f^*A\to B\),
\(\eta^1_A;H(\operatorname{sc}^1(f,\psi))
=H^1(f,\psi);\eta^1_B\).

Source: derived here.
-/
@[reassoc]
theorem mapShortComplexH1_homology (A : Rep k G) (B : Rep k G')
    (f : G' →* G) (ψ : res f A ⟶ B) :
    (H1Iso A).hom ≫ ShortComplex.leftHomologyMap' (mapShortComplexH1 f ψ)
        (shortComplexH1 A).moduleCatLeftHomologyData
        (shortComplexH1 B).moduleCatLeftHomologyData =
      map f ψ 1 ≫ (H1Iso B).hom := by
  apply (cancel_epi (H1π A)).1
  calc
    _ = (shortComplexH1 A).moduleCatLeftHomologyData.π ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH1 f ψ)
          (shortComplexH1 A).moduleCatLeftHomologyData
          (shortComplexH1 B).moduleCatLeftHomologyData := by
      rw [← Category.assoc, h1PiIso]
    _ = mapCocycles₁ f ψ ≫ (shortComplexH1 B).moduleCatLeftHomologyData.π :=
      ShortComplex.leftHomologyπ_naturality' _ _ _
    _ = mapCocycles₁ f ψ ≫ H1π B ≫ (H1Iso B).hom := by rw [h1PiIso]
    _ = _ := by rw [H1π_comp_map_assoc]

/-- **The degree-two map agrees with its short-complex homology map.**
For the same \(f,\psi\),
\(\eta^2_A;H(\operatorname{sc}^2(f,\psi))
=H^2(f,\psi);\eta^2_B\).

Source: derived here.
-/
@[reassoc]
theorem mapShortComplexH2_homology (A : Rep k G) (B : Rep k G')
    (f : G' →* G) (ψ : res f A ⟶ B) :
    (H2Iso A).hom ≫ ShortComplex.leftHomologyMap' (mapShortComplexH2 f ψ)
        (shortComplexH2 A).moduleCatLeftHomologyData
        (shortComplexH2 B).moduleCatLeftHomologyData =
      map f ψ 2 ≫ (H2Iso B).hom := by
  apply (cancel_epi (H2π A)).1
  calc
    _ = (shortComplexH2 A).moduleCatLeftHomologyData.π ≫
        ShortComplex.leftHomologyMap' (mapShortComplexH2 f ψ)
          (shortComplexH2 A).moduleCatLeftHomologyData
          (shortComplexH2 B).moduleCatLeftHomologyData := by
      rw [← Category.assoc, h2PiIso]
    _ = mapCocycles₂ f ψ ≫ (shortComplexH2 B).moduleCatLeftHomologyData.π :=
      ShortComplex.leftHomologyπ_naturality' _ _ _
    _ = mapCocycles₂ f ψ ≫ H2π B ≫ (H2Iso B).hom := by rw [h2PiIso]
    _ = _ := by rw [H2π_comp_map_assoc]

end groupCohomology
