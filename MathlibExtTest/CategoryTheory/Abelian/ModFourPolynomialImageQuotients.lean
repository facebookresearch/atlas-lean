/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialQuotientInjectivity
public import MathlibExtTest.CategoryTheory.Abelian.ModFourNonflatReadoutKernelImages

/-!
# Nonflat polynomial image quotients and an ambient nonzero operator

The native nonflat split tensor arrow has a nonzero original identity image.
The polynomial $t-1$ annihilates its compared inclusion image and hence the
specified original kernel-quotient factor. The same native polynomial operator
on the ambient homology is nonzero, detected by the second coordinate. Thus the
actual image statement cannot be replaced by ambient polynomial vanishing.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourPolynomialImageQuotients

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourNonexactSingleHomologyCoefficient
open MathlibExtTest.ModFourNonexactSplitCoefficientArrows
open MathlibExtTest.ModFourSplitArrowPolynomialKernels
open MathlibExtTest.ModFourNonflatReadoutKernelImages

private instance : T.Additive := by infer_instance
private instance : U.Additive := by infer_instance

/-- **The actual two-term integer weights specify the polynomial $t-1$.**
Fix a natural index $i$. The integer weight is $-1$ at $i=0$ and $1$ otherwise;
on the finite set $\{0,1\}$ it gives $p(t)=t-1$.
These explicit weights are data for the native finite-polynomial readout.

Source: derived here. -/
def projectorDifferenceWeights (i : ℕ) : ℤ := if i = 0 then -1 else 1

private lemma projector_difference_sum (n : ℤ) :
    (∑ i ∈ ({0, 1} : Finset ℕ), projectorDifferenceWeights i •
      ((End.of (HomologicalComplex.homologyMap
        ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n)) ^ i).asHom) =
    HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n - 𝟙 _ := by
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [projectorDifferenceWeights, if_pos rfl, if_neg one_ne_zero,
    pow_zero, pow_one, End.one_asHom, neg_one_zsmul, one_zsmul]
  simp only [sub_eq_add_neg, add_comm]

private lemma unit_projector : projectorCoefficient.app P ≫ vectorUnitIso.hom =
    vectorUnitIso.hom ≫ (coordinateProjection ≫ coordinateInclusion) := by
  change (((tensoringLeft C).map coordinateProjection ≫
    (tensoringLeft C).map coordinateInclusion).app P) ≫ vectorUnitIso.hom = _
  rw [← Functor.map_comp]
  change ((coordinateProjection ≫ coordinateInclusion) ▷ (𝟙_ C)) ≫ (ρ_ V).hom =
    (ρ_ V).hom ≫ (coordinateProjection ≫ coordinateInclusion)
  exact MonoidalCategory.rightUnitor_naturality (coordinateProjection ≫ coordinateInclusion)

private lemma projector_source_ne_id : projectorCoefficient.app P ≠ 𝟙 _ := by
  intro h
  have hm : coordinateProjection ≫ coordinateInclusion = 𝟙 V := by
    apply (cancel_epi vectorUnitIso.hom).1
    rw [← unit_projector, h, Category.id_comp, Category.comp_id]
  have hv := congrArg (fun f : V ⟶ V => f ((0 : M₀), (1 : M₀))) hm
  change (0 : M₀ × M₀) = ((0 : M₀), (1 : M₀)) at hv
  exact (by decide : (1 : M₀) ≠ 0) (congrArg Prod.snd hv).symm

private lemma projector_homology_ne_id (n : ℤ) :
    HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n ≠ 𝟙 _ := by
  intro h
  have hs := singleSourceHomologyComparison_mapped_natTrans U U P zeroComplex n
    projectorCoefficient (identityClass n)
  change mappedIdentityHomology n ≫ HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n =
    projectorCoefficient.app P ≫ mappedIdentityHomology n at hs
  rw [h, Category.comp_id] at hs
  letI : IsIso (mappedIdentityHomology n) := mappedIdentityHomology_isIso n
  apply projector_source_ne_id
  apply (cancel_mono (mappedIdentityHomology n)).1
  simpa only [Category.id_comp] using hs.symm

/-- **The native nonflat identity image gives a nonzero original quotient factor.**
Fix $R=\mathbb Z/4$, free $P=R$, quotient $M=\mathbb Z/2$, two-coordinate
$V=M^2$, native nonflat tensor $T,U$, split $s:\pi\to\iota$, actual
$u=\iota,v=\pi$, original unbounded $Z^n=P,d_Z=0$ and $n\in\mathbb Z$.
The native compared factor of the original identity quotient class is nonzero:
it is the actual nonzero $r_{\iota,P,Z,n}([\mathrm{id}_P])$.
No exactness or projectivity of $U(P)$ is supplied.

Source: derived here. -/
lemma nonflat_identity_native_quotient_factor_ne_zero (n : ℤ) :
    coefficientArrowReadout_compared_quotient_factor U T T U
        projectionCoefficient inclusionCoefficient splitCoefficientSquare
        inclusionCoefficient projectionCoefficient inclusion_projection_coefficient
        inclusion_projection_coefficient P zeroComplex n
        (QuotientAddGroup.mk (identityClass n)) ≠ 0 := by
  rw [coefficientArrowReadout_compared_quotient_factor_mk]
  exact nonflat_inclusion_identity_readout_ne_zero n

/-- **The actual polynomial $t-1$ annihilates every compared nonflat inclusion image.**
For $R=\mathbb Z/4$, free $P=R$, quotient $M=\mathbb Z/2$, native nonflat
$T,U$, actual inclusion arrow $\iota:T\to U$, its native projector arrow
endomorphism, original $Z^n=P,d_Z=0$, $n\in\mathbb Z$ and original $x$,
the finite polynomial readout with weights $(-1,1)$ is zero.
The actual inclusion readout is fixed by the native projector, so its difference
with the identity vanishes on this image, without ambient vanishing.

Source: derived here. -/
lemma nonflat_inclusion_polynomial_difference_zero (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) zeroComplex n) :
    coefficientArrowPolynomialReadout T U inclusionCoefficient P zeroComplex n
      inclusionArrowEnd {0, 1} projectorDifferenceWeights x = 0 := by
  change coefficientHomologyReadout T U inclusionCoefficient P zeroComplex n x ≫
    (∑ i ∈ ({0, 1} : Finset ℕ), projectorDifferenceWeights i •
      ((End.of (HomologicalComplex.homologyMap
        ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n)) ^ i).asHom) = 0
  rw [projector_difference_sum]
  exact inclusion_readout_projector_difference_zero P zeroComplex n x

/-- **The specified native split-polynomial quotient factor is zero on every original class.**
Fix $R=\mathbb Z/4$, free $P=R$, native nonflat $T,U$, actual split square
$s:\pi\to\iota$, original $Z^n=P,d_Z=0$ and $n\in\mathbb Z$.
For the intertwined native projection/inclusion arrow endomorphisms and
$p(t)=t-1$, the compared native original kernel-quotient factor is the zero
additive map. Every original quotient generator maps to the actual annihilated
inclusion image; no ambient Hom or homology operator is declared zero.

Source: derived here. -/
lemma nonflat_polynomial_native_quotient_factor_zero (n : ℤ) :
    coefficientArrowPolynomialReadout_compared_quotient_factor U T
        projectionCoefficient P zeroComplex n T U inclusionCoefficient splitCoefficientSquare
        projectionArrowEnd inclusionArrowEnd actual_split_end_intertwiner
        inclusionCoefficient projectionCoefficient inclusion_projection_coefficient
        inclusion_projection_coefficient {0, 1} projectorDifferenceWeights = 0 := by
  apply AddMonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  change coefficientArrowPolynomialReadout T U inclusionCoefficient P zeroComplex n
    inclusionArrowEnd {0, 1} projectorDifferenceWeights x = 0
  exact nonflat_inclusion_polynomial_difference_zero n x

/-- **The same native polynomial is nonzero on the ambient nonflat target homology.**
For $R=\mathbb Z/4$, quotient $M=\mathbb Z/2$, $V=M^2$, native nonflat
$U=V\otimes_R-$, actual first-coordinate projector $e$, original unbounded
$Z^n=R,d_Z=0$ and every $n\in\mathbb Z$,
$H^n(U(e))-\mathrm{id}\ne0$. The second coordinate proves the actual
source projector is not the identity; the native invertible identity readout
then detects the distinct homology map. This contrasts with its proved vanishing
on the actual inclusion image.

Source: derived here. -/
lemma nonflat_ambient_projector_difference_ne_zero (n : ℤ) :
    HomologicalComplex.homologyMap
      ((projectorCoefficient.mapHomologicalComplex (.up ℤ)).app zeroComplex) n - 𝟙 _ ≠ 0 := by
  intro h
  exact projector_homology_ne_id n (sub_eq_zero.mp h)

end MathlibExtTest.ModFourPolynomialImageQuotients
