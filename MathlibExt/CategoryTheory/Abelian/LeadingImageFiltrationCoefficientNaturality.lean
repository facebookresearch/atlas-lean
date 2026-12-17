/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeadingImageFiltrationBoundaryNaturality

/-!
# Coefficient maps on the actual leading-image filtration comparison

Zero-preserving functors map an actual short complex to short complexes,
and an arbitrary coefficient natural transformation maps the resulting
short-complex/full-object squares. The native image and cokernel maps
therefore give actual maps on the associated image-filtration grades.

If the two mapped exact pairs are exact, their constructed leading-image
comparisons commute with these coefficient maps. Exactness here is the
literal exactness of the two long-exact-sequence pairs being used.
Zero preservation or additivity alone is not asserted to imply it.
No preservation of images, quotient objects, or a chosen comparison
isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C)
  (F G : C ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (τ : F ⟶ G)

private lemma nativeCoefficientShortComplexMap_id :
    S.mapNatTrans (𝟙 F) = 𝟙 (S.map F) := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · rfl

private lemma nativeCoefficientShortComplexMap_comp
    (L : C ⥤ D) [L.PreservesZeroMorphisms] (σ : G ⟶ L) :
    S.mapNatTrans (τ ≫ σ) = S.mapNatTrans τ ≫ S.mapNatTrans σ := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · rfl

variable {H : C} (j : S.X₂ ⟶ H)

/-- **An actual coefficient transformation maps the associated grades.**
For the same \(C,D,S,F,G,\tau\) and actual full-object map \(j:S.X_2\to H\),
the naturality square on \(j\) gives
\[
G(F(S.f),F(j))\longrightarrow G(G(S.f),G(j)).
\]
This is the native cokernel map on the actual image-filtration square.
The coefficient transformation need not be invertible.

Source: derived here. -/
def imageFiltrationCoefficientGradeMap :
    imageFiltrationGrade (F.map S.f) (F.map j) ⟶
      imageFiltrationGrade (G.map S.f) (G.map j) :=
  imageFiltrationGradeTransport (S.mapNatTrans τ)
    (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm

/-- **The coefficient grade map retains the actual current-step component.**
For the same data, the original grade projections satisfy
\[
G(\tau)\circ p_F=p_G\circ\tau_{S.X_2}.
\]
No image-preservation comparison is needed to identify this square.

Source: derived here. -/
@[reassoc]
theorem imageFiltrationCoefficientGradeMap_projection :
    imageFiltrationGradeProjection (F.map S.f) (F.map j) ≫
        imageFiltrationCoefficientGradeMap S F G τ j =
      τ.app S.X₂ ≫ imageFiltrationGradeProjection (G.map S.f) (G.map j) :=
  imageFiltrationGradeProjection_transport (S.mapNatTrans τ)
    (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm

/-- **The two actual mapped leading-image comparisons commute with coefficients.**
For the same \(C,D,S,F,G,\tau,j\), suppose the actual short complexes
\(F(S)\) and \(G(S)\) are exact. Their constructed leading-image maps
satisfy
\[
G(\tau)\circ\lambda_F
  =\lambda_G\circ\operatorname{im}(\tau_{S.X_2},\tau_{S.X_3}).
\]
The exactness hypotheses are those of the actual mapped long-exact pairs;
the theorem does not infer exactness from additivity or zero preservation.

Source: derived here. -/
theorem leadingImageToFiltrationGrade_coefficient_naturality
    (hF : (S.map F).Exact) (hG : (S.map G).Exact) :
    leadingImageToFiltrationGrade (S.map F) hF (F.map j) ≫
        imageFiltrationCoefficientGradeMap S F G τ j =
      leadingImageTransport (S.mapNatTrans τ) ≫
        leadingImageToFiltrationGrade (S.map G) hG (G.map j) :=
  leadingImageToFiltrationGrade_naturality (S.mapNatTrans τ)
    (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm hF hG

/-- **Identity coefficient transport gives the identity associated-grade map.**
For the same \(C,D,S,F,j\), the map induced by \(1_F\) is the
identity of the actual image-filtration grade.

Source: derived here. -/
theorem imageFiltrationCoefficientGradeMap_id :
    imageFiltrationCoefficientGradeMap S F F (𝟙 F) j =
      𝟙 (imageFiltrationGrade (F.map S.f) (F.map j)) := by
  simpa only [imageFiltrationCoefficientGradeMap, nativeCoefficientShortComplexMap_id,
    NatTrans.id_app] using imageFiltrationGradeTransport_id (S.map F) (F.map j)

/-- **Associated-grade coefficient transport preserves actual composition.**
For the same \(C,D,S,j\), zero-preserving \(F,G,L:C\to D\), and
\(\tau:F\Rightarrow G,\sigma:G\Rightarrow L\),
the map of \(\sigma\circ\tau\) equals the composite of the two grade maps.
All full-object and middle components remain the original coefficient maps.

Source: derived here. -/
theorem imageFiltrationCoefficientGradeMap_comp
    (L : C ⥤ D) [L.PreservesZeroMorphisms] (σ : G ⟶ L) :
    imageFiltrationCoefficientGradeMap S F L (τ ≫ σ) j =
      imageFiltrationCoefficientGradeMap S F G τ j ≫
        imageFiltrationCoefficientGradeMap S G L σ j := by
  simpa only [imageFiltrationCoefficientGradeMap, nativeCoefficientShortComplexMap_comp,
    NatTrans.comp_app] using
    imageFiltrationGradeTransport_comp (S.mapNatTrans τ)
      (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm
      (S.mapNatTrans σ) (L.map j) (σ.app H) (σ.naturality j).symm

section Boundaries

variable {W : C} (b : W ⟶ S.X₂) (hbj : b ≫ j = 0)

include hbj in
private lemma coefficientFullBoundaryZero :
    F.map b ≫ F.map j = 0 := by
  rw [← F.map_comp, hbj, Functor.map_zero]

/-- **Actual coefficient naturality transports the leading-boundary cokernels.**
For the same \(C,D,S,F,G,\tau,j\) and an actual boundary \(b:W\to S.X_2\),
the naturality square on \(b\) and the native leading-image transport give
the cokernel map between \(F(b)e_{F(\alpha)}\) and \(G(b)e_{G(\alpha)}\).
No image-preservation or quotient isomorphism is assumed.

Source: derived here. -/
def imageFiltrationCoefficientBoundaryMap :
    cokernel (F.map b ≫ factorThruImage (F.map S.g)) ⟶
      cokernel (G.map b ≫ factorThruImage (G.map S.g)) :=
  leadingBoundaryCokernelTransport (S.mapNatTrans τ)
    (F.map b) (G.map b) (τ.app W) (τ.naturality b)

/-- **The coefficient boundary-cokernel map retains the native leading-image square.**
For the same data, its composite with the source cokernel projection is the
native coefficient leading-image map followed by the target projection.

Source: derived here. -/
@[reassoc]
theorem imageFiltrationCoefficientBoundaryMap_projection :
    cokernel.π (F.map b ≫ factorThruImage (F.map S.g)) ≫
        imageFiltrationCoefficientBoundaryMap S F G τ b =
      leadingImageTransport (S.mapNatTrans τ) ≫
        cokernel.π (G.map b ≫ factorThruImage (G.map S.g)) :=
  leadingBoundaryCokernelTransport_projection (S.mapNatTrans τ)
    (F.map b) (G.map b) (τ.app W) (τ.naturality b)

variable (hF : (S.map F).Exact) (hG : (S.map G).Exact)
  (hBF : (ShortComplex.mk (F.map b) (F.map j)
    (coefficientFullBoundaryZero S F j b hbj)).Exact)
  (hBG : (ShortComplex.mk (G.map b) (G.map j)
    (coefficientFullBoundaryZero S G j b hbj)).Exact)

/-- **The actual mapped boundary-quotient isomorphisms commute with coefficients.**
For the same \(C,D,S,F,G,\tau,j,b\), assume the two actual mapped
leading pairs and full-boundary pairs are exact. Their constructed isomorphisms
from boundary cokernels to associated grades commute with the original
coefficient maps. These are literal long-exact-pair hypotheses; no
exactness of the coefficient functors is inferred from zero preservation.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_coefficient_hom_naturality :
    (leadingBoundaryFiltrationGradeIso (S.map F) hF (F.map b) (F.map j)
      (coefficientFullBoundaryZero S F j b hbj) hBF).hom ≫
        imageFiltrationCoefficientGradeMap S F G τ j =
      imageFiltrationCoefficientBoundaryMap S F G τ b ≫
        (leadingBoundaryFiltrationGradeIso (S.map G) hG (G.map b) (G.map j)
          (coefficientFullBoundaryZero S G j b hbj) hBG).hom :=
  leadingBoundaryFiltrationGradeIso_hom_naturality (S.mapNatTrans τ)
    (F.map b) (G.map b) (τ.app W) (τ.naturality b) hF hG
    (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm
    (coefficientFullBoundaryZero S F j b hbj) (coefficientFullBoundaryZero S G j b hbj)
    hBF hBG

/-- **The inverse actual boundary-quotient comparisons commute with coefficients.**
For the same actual \(C,D,S,F,G,\tau,j,b\) and four exact pairs,
the inverse grade-to-boundary-cokernel maps obey the corresponding
coefficient square. No invertibility of \(\tau\) is required.

Source: derived here. -/
theorem leadingBoundaryFiltrationGradeIso_coefficient_inv_naturality :
    imageFiltrationCoefficientGradeMap S F G τ j ≫
        (leadingBoundaryFiltrationGradeIso (S.map G) hG (G.map b) (G.map j)
          (coefficientFullBoundaryZero S G j b hbj) hBG).inv =
      (leadingBoundaryFiltrationGradeIso (S.map F) hF (F.map b) (F.map j)
        (coefficientFullBoundaryZero S F j b hbj) hBF).inv ≫
          imageFiltrationCoefficientBoundaryMap S F G τ b :=
  leadingBoundaryFiltrationGradeIso_inv_naturality (S.mapNatTrans τ)
    (F.map b) (G.map b) (τ.app W) (τ.naturality b) hF hG
    (F.map j) (G.map j) (τ.app H) (τ.naturality j).symm
    (coefficientFullBoundaryZero S F j b hbj) (coefficientFullBoundaryZero S G j b hbj)
    hBF hBG

end Boundaries

end CategoryTheory
