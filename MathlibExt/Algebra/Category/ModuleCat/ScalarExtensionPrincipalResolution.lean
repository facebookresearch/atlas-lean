/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Category.ModuleCat.CanonicalScalarExtensionLiftCoordinates
public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplexTransport

/-!
**Scalar tensor transport of the regular principal projective model.**

For $f:R\to S$, use the full principal-model lift $h=\max(u_R,u_S,v)$,
while retaining the coefficient functor $E_f(M)=M\otimes_R S$.
The full regular unit identifies the mapped two-term presentation with
$S_S^h\xrightarrow{\lambda_{f(a)}}S_S^h\to(S/f(a)S)^h$.

If $a$ and $f(a)$ are left regular, the resulting comparison is an isomorphism
between the mapped existing regular projective complex over $R$ and the existing
regular projective complex over $S$. Its degree-zero augmentation is the original
tensor quotient projection followed by the full quotient coordinate.

The mapped terms are projective by the extension–restriction adjunction.
The principal model comparison proves its augmentation is a quasi-isomorphism;
global preservation of homology by $E_f$ is unnecessary.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ProjectiveResolution

namespace ModuleCat.RegularElement

universe uR uS v

variable (R : Type uR) (S : Type uS) [Ring R] [Ring S] (f : R →+* S)

/-- **Full principal presentation under scalar extension.**

For $f:R\to S$, $a\in R$ and $h=\max(u_R,u_S,v)$, the full regular unit and
quotient coordinate construct an isomorphism from the $E_f$-image of the
full principal presentation over $R$ to the full principal presentation over $S$.
This is a complex isomorphism before regularity is imposed.

Source: derived here.
-/
def principalScalarExtensionFullSequenceIso (a : R) :
    (sequence.{uR, max uR uS v} R a).map (principalScalarExtension.{uR, uS, v} R S f) ≅
      sequence.{uS, max uR uS v} S (f a) :=
  ShortComplex.isoMk (principalScalarExtensionFullRegularIso R S f)
    (principalScalarExtensionFullRegularIso R S f) (principalScalarExtensionFullQuotientIso R S f a)
    (principalScalarExtensionFullRegularIso_leftMultiplication R S f a).symm
    (principalScalarExtensionFullQuotientIso_π R S f a).symm

/-- **Comparison of mapped regular projective complexes.**

For $f:R\to S$, left-regular $a,f(a)$ and the full principal lift $h$,
the mapped existing projective complex of $(R/aR)^h$ is isomorphic to the
existing projective complex of $(S/f(a)S)^h$. Its two nonzero components
are the full regular tensor unit; higher zero components are canonical.

Source: derived here.
-/
def principalScalarExtensionResolutionComplexIso (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    ((principalScalarExtension.{uR, uS, v} R S f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (projectiveResolution.{uR, max uR uS v} R a ha).complex ≅
      (projectiveResolution.{uS, max uR uS v} S (f a) hfa).complex :=
  presentationComplexMapIso (principalScalarExtension R S f) (sequence.{uR, max uR uS v} R a) ≪≫
    presentationComplexOfIso (principalScalarExtensionFullSequenceIso R S f a)

/-- **Degree-zero model comparison.**

For $f:R\to S$ and left-regular $a,f(a)$, the comparison of the two full
regular projective complexes has degree-zero component $u_f^h:E_f(R_R^h)\to S_S^h$.

Source: derived here.
-/
theorem principalScalarExtensionResolutionComplexIso_hom_f_zero (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    (principalScalarExtensionResolutionComplexIso.{uR, uS, v} R S f a ha hfa).hom.f 0 =
      (principalScalarExtensionFullRegularIso R S f).hom := by
  simp only [principalScalarExtensionResolutionComplexIso, Iso.trans_hom, HomologicalComplex.comp_f,
    presentationComplexMapIso_hom_f_zero, presentationComplexOfIso_hom_f_zero,
    principalScalarExtensionFullSequenceIso, ShortComplex.isoMk, Category.id_comp]

/-- **Degree-one model comparison.**

For $f:R\to S$ and left-regular $a,f(a)$, the comparison of the two full
regular projective complexes has degree-one component $u_f^h:E_f(R_R^h)\to S_S^h$.

Source: derived here.
-/
theorem principalScalarExtensionResolutionComplexIso_hom_f_one (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    (principalScalarExtensionResolutionComplexIso.{uR, uS, v} R S f a ha hfa).hom.f 1 =
      (principalScalarExtensionFullRegularIso R S f).hom := by
  simp only [principalScalarExtensionResolutionComplexIso, Iso.trans_hom, HomologicalComplex.comp_f,
    presentationComplexMapIso_hom_f_one, presentationComplexOfIso_hom_f_one,
    principalScalarExtensionFullSequenceIso, ShortComplex.isoMk, Category.id_comp]

/-- **Augmentation of the mapped principal complex.**

For $f:R\to S$, left-regular $a\in R$ and the full lift $h$, the mapped
regular projective complex has its canonical degree-zero map to
$E_f((R/aR)^h)$, given by tensoring the original quotient projection.
The map to the single-object complex is constructed by its degree-zero universal property.

Source: derived here.
-/
def principalScalarExtensionMappedAugmentation (a : R) (ha : IsLeftRegular a) :
    ((principalScalarExtension.{uR, uS, v} R S f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (projectiveResolution.{uR, max uR uS v} R a ha).complex ⟶
      (ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).obj
        ((principalScalarExtension R S f).obj (quotient.{uR, max uR uS v} R a)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(principalScalarExtension R S f).map (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)), by
      change (principalScalarExtension R S f).map
          ((projectiveResolution.{uR, max uR uS v} R a ha).complex.d 1 0) ≫
        (principalScalarExtension R S f).map (cokernel.π (leftMultiplication R a)) = 0
      rw [projectiveResolution_d_one_zero, ← Functor.map_comp, cokernel.condition,
        Functor.map_zero]⟩

/-- **Original quotient component of the mapped augmentation.**

For $f:R\to S$ and left-regular $a\in R$, the mapped principal augmentation
has degree-zero component $E_f(\pi_a^h)$ with the original full-lift quotient projection.

Source: derived here.
-/
theorem principalScalarExtensionMappedAugmentation_f_zero (a : R) (ha : IsLeftRegular a) :
    (principalScalarExtensionMappedAugmentation.{uR, uS, v} R S f a ha).f 0 =
      (principalScalarExtension R S f).map
        (cokernel.π (leftMultiplication.{uR, max uR uS v} R a)) :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- **Scalar target of the mapped principal augmentation.**

For $f:R\to S$ and left-regular $a\in R$, postcompose the mapped principal
augmentation by the single-object map of
$E_f((R/aR)^h)\simeq(S/f(a)S)^h$.
This retains the original quotient map and its full-lift tensor coordinate.

Source: derived here.
-/
def principalScalarExtensionMappedAugmentationToTarget (a : R) (ha : IsLeftRegular a) :
    ((principalScalarExtension.{uR, uS, v} R S f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (projectiveResolution.{uR, max uR uS v} R a ha).complex ⟶
      (ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).obj
        (quotient.{uS, max uR uS v} S (f a)) :=
  principalScalarExtensionMappedAugmentation R S f a ha ≫
    (ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).map
      (principalScalarExtensionFullQuotientIso R S f a).hom

/-- **Augmented model comparison under local target regularity.**

For $f:R\to S$ and left-regular $a,f(a)$, the full regular complex comparison
commutes with the mapped augmentation and the target regular-resolution augmentation.
The degree-zero square is the full quotient projection formula.

Source: derived here.
-/
@[reassoc]
theorem principalScalarExtensionResolutionComplexIso_augmentation (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    (principalScalarExtensionResolutionComplexIso.{uR, uS, v} R S f a ha hfa).hom ≫
        (projectiveResolution.{uS, max uR uS v} S (f a) hfa).π =
      principalScalarExtensionMappedAugmentationToTarget R S f a ha := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change ((principalScalarExtensionResolutionComplexIso R S f a ha hfa).hom ≫
      (projectiveResolution.{uS, max uR uS v} S (f a) hfa).π).f 0 =
    (principalScalarExtensionMappedAugmentationToTarget R S f a ha).f 0
  rw [HomologicalComplex.comp_f, principalScalarExtensionResolutionComplexIso_hom_f_zero]
  change (principalScalarExtensionFullRegularIso R S f).hom ≫
      (presentationAugmentation (sequence.{uS, max uR uS v} S (f a))).f 0 = _
  rw [presentationAugmentation_f_zero]
  change (principalScalarExtensionFullRegularIso R S f).hom ≫
      cokernel.π (leftMultiplication.{uS, max uR uS v} S (f a)) =
    (principalScalarExtensionMappedAugmentation R S f a ha).f 0 ≫
      (principalScalarExtensionFullQuotientIso R S f a).hom
  rw [principalScalarExtensionMappedAugmentation_f_zero]
  exact (principalScalarExtensionFullQuotientIso_π R S f a).symm

/-- **Quasi-isomorphism of the mapped principal augmentation to its scalar target.**

For $f:R\to S$ and left-regular $a,f(a)$, the mapped regular projective complex
augments quasi-isomorphically to $(S/f(a)S)^h$.
This follows from the explicit target regular-model comparison.

Source: derived here.
-/
theorem principalScalarExtensionMappedAugmentationToTarget_quasiIso (a : R)
    (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) :
    HomologicalComplex.QuasiIso
      (principalScalarExtensionMappedAugmentationToTarget.{uR, uS, v} R S f a ha) := by
  rw [← principalScalarExtensionResolutionComplexIso_augmentation R S f a ha hfa]
  infer_instance

/-- **Quasi-isomorphism of the original mapped principal augmentation.**

For $f:R\to S$ and left-regular $a,f(a)$, tensoring the original full-lift
quotient augmentation gives a quasi-isomorphism to $E_f((R/aR)^h)$.
The target single-object quotient coordinate is an isomorphism, so it may be cancelled.

Source: derived here.
-/
theorem principalScalarExtensionMappedAugmentation_quasiIso (a : R)
    (ha : IsLeftRegular a) (hfa : IsLeftRegular (f a)) :
    HomologicalComplex.QuasiIso (principalScalarExtensionMappedAugmentation.{uR, uS, v} R S f a ha) := by
  haveI : HomologicalComplex.QuasiIso
      (principalScalarExtensionMappedAugmentation.{uR, uS, v} R S f a ha ≫
        (ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).map
          (principalScalarExtensionFullQuotientIso R S f a).hom) := by
    change HomologicalComplex.QuasiIso
      (principalScalarExtensionMappedAugmentationToTarget.{uR, uS, v} R S f a ha)
    exact principalScalarExtensionMappedAugmentationToTarget_quasiIso R S f a ha hfa
  exact HomologicalComplex.quasiIso_of_comp_right _
    ((ChainComplex.single₀ (ModuleCat.{max uR uS v} Sᵐᵒᵖ)).map
      (principalScalarExtensionFullQuotientIso R S f a).hom)

/-- **Mapped regular principal projective resolution without global exactness.**

For $f:R\to S$ and left-regular $a,f(a)$, the mapped existing regular
projective complex, its degreewise projectivity and its earned augmentation
quasi-isomorphism form a projective resolution of $E_f((R/aR)^h)$.
No global homology-preservation hypothesis on $E_f$ is required.

Source: derived here.
-/
def principalScalarExtensionMappedProjectiveResolution (a : R) (ha : IsLeftRegular a)
    (hfa : IsLeftRegular (f a)) :
    ProjectiveResolution ((principalScalarExtension.{uR, uS, v} R S f).obj
      (quotient.{uR, max uR uS v} R a)) where
  complex := ((principalScalarExtension R S f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (projectiveResolution.{uR, max uR uS v} R a ha).complex
  projective n := by
    letI : (principalScalarExtension.{uR, uS, v} R S f).PreservesProjectiveObjects :=
      principalScalarExtension_preservesProjectiveObjects R S f
    letI : Projective ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n) :=
      (projectiveResolution.{uR, max uR uS v} R a ha).projective n
    change Projective ((principalScalarExtension R S f).obj
      ((projectiveResolution.{uR, max uR uS v} R a ha).complex.X n))
    infer_instance
  π := principalScalarExtensionMappedAugmentation R S f a ha
  quasiIso := principalScalarExtensionMappedAugmentation_quasiIso R S f a ha hfa

end ModuleCat.RegularElement
