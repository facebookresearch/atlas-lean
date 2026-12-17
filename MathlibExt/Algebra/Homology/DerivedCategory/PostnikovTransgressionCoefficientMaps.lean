/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFiveTermTransgressionNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermInfinityNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityWindow

/-!
# Coefficient maps of the original Postnikov transgression

The constructed coefficient spectral-sequence map acts on the signed
\(d_2:E_2^{0,1}\to E_2^{2,0}\) of the original Postnikov sequence. Its
native commutation equation gives the actual kernel and cokernel maps.
The same map acts on genuine infinity pages and retains the low-degree
third-page comparison, with first-quadrant support explicitly given.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

/-- **Original coefficient transgression square.** The actual second
page of the coefficient sequence map commutes with the same signed \(d_2\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovTransgression_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by decide)).f (0, 1) ≫
        (nativeRightDerivedPostnikovSpectralSequence G' X).nativeFiveTermTransgression =
      (nativeRightDerivedPostnikovSpectralSequence G X).nativeFiveTermTransgression ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by decide)).f
          (2, 0) :=
  (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).
    nativeFiveTermTransgression_naturality

/-- **Actual coefficient map of the transgression kernel.** It is the
native kernel map of the original coefficient transgression square.

Source: derived here. -/
def nativeRightDerivedPostnikovTransgressionKernelCoefficientMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    kernel (nativeRightDerivedPostnikovSpectralSequence G X).nativeFiveTermTransgression ⟶
      kernel (nativeRightDerivedPostnikovSpectralSequence G' X).nativeFiveTermTransgression :=
  (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).
    nativeFiveTermTransgressionKernelMap

/-- **Kernel coefficient inclusion.** The same kernel map retains the
original inclusion into \(E_2^{0,1}\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovTransgressionKernelCoefficientMap_ι
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    nativeRightDerivedPostnikovTransgressionKernelCoefficientMap τ X ≫
        kernel.ι (nativeRightDerivedPostnikovSpectralSequence G' X).nativeFiveTermTransgression =
      kernel.ι (nativeRightDerivedPostnikovSpectralSequence G X).nativeFiveTermTransgression ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by decide)).f
          (0, 1) :=
  (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).
    nativeFiveTermTransgressionKernelMap_ι

/-- **Actual coefficient map of the transgression cokernel.** It is the
native cokernel map of the same coefficient transgression square.

Source: derived here. -/
def nativeRightDerivedPostnikovTransgressionCokernelCoefficientMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    cokernel (nativeRightDerivedPostnikovSpectralSequence G X).nativeFiveTermTransgression ⟶
      cokernel (nativeRightDerivedPostnikovSpectralSequence G' X).nativeFiveTermTransgression :=
  (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).
    nativeFiveTermTransgressionCokernelMap

/-- **Cokernel coefficient projection.** The same cokernel map retains
the original projection from \(E_2^{2,0}\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovTransgressionCokernelCoefficientMap_π
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    cokernel.π (nativeRightDerivedPostnikovSpectralSequence G X).nativeFiveTermTransgression ≫
        nativeRightDerivedPostnikovTransgressionCokernelCoefficientMap τ X =
      ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by decide)).f
          (2, 0) ≫
        cokernel.π (nativeRightDerivedPostnikovSpectralSequence G' X).nativeFiveTermTransgression :=
  (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).
    nativeFiveTermTransgressionCokernelMap_π

variable [LocallySmall.{vA} A] [WellPowered.{vA} A] [HasWidePullbacks.{vA} A]
  [HasCoproducts.{vA} A]

/-- **Genuine infinity coefficient map.** This uses the original native
intersection of cycles and supremum of boundaries for both sequences.

Source: derived here. -/
def nativeRightDerivedPostnikovInfinityCoefficientMap
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) (pq : ℤ × ℤ) :
    nativeInfinityPage (nativeRightDerivedPostnikovSpectralSequence G X) pq ⟶
      nativeInfinityPage (nativeRightDerivedPostnikovSpectralSequence G' X) pq :=
  nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) pq

/-- **Low-degree original infinity coefficient square.** Actual
first-quadrant support gives the original infinity-to-third-page reader,
natural under the constructed coefficient map.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityPageThree_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C)
    (hNegG : ∀ pq : ℤ × ℤ, pq.1 < 0 →
      IsZero (((nativeRightDerivedPostnikovSpectralSequence G X).page 2 (by decide)).X pq))
    (hLowG : ∀ pq : ℤ × ℤ, pq.2 < 0 →
      IsZero (((nativeRightDerivedPostnikovSpectralSequence G X).page 2 (by decide)).X pq))
    (hNegG' : ∀ pq : ℤ × ℤ, pq.1 < 0 →
      IsZero (((nativeRightDerivedPostnikovSpectralSequence G' X).page 2 (by decide)).X pq))
    (hLowG' : ∀ pq : ℤ × ℤ, pq.2 < 0 →
      IsZero (((nativeRightDerivedPostnikovSpectralSequence G' X).page 2 (by decide)).X pq))
    (pq : ℤ × ℤ) (hp : pq.1 < 3) (hq : pq.2 < 2) :
    nativeRightDerivedPostnikovInfinityCoefficientMap τ X pq ≫
        ((nativeRightDerivedPostnikovSpectralSequence G' X).
          nativeFiveTermInfinityPageThreeIso hNegG' hLowG' pq hp hq).hom =
      ((nativeRightDerivedPostnikovSpectralSequence G X).
          nativeFiveTermInfinityPageThreeIso hNegG hLowG pq hp hq).hom ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 3 (by decide)).f pq :=
  nativeFiveTermInfinityPageThreeIso_naturality
    (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
    hNegG hLowG hNegG' hLowG' pq hp hq

/-- **Connective-source infinity coefficient square.** The original
lower bound \(X\in D^{\ge0}\) earns all four first-quadrant support
conditions, so no second-page family or zero-profile hypothesis is needed.

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityPageThree_coefficient_naturality_of_connective
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) [X.IsGE 0]
    (pq : ℤ × ℤ) (hp : pq.1 < 3) (hq : pq.2 < 2) :
    nativeRightDerivedPostnikovInfinityCoefficientMap τ X pq ≫
        ((nativeRightDerivedPostnikovSpectralSequence G' X).
          nativeFiveTermInfinityPageThreeIso
            (fun ij hi => G'.nativeRightDerivedPostnikov_initial_negative X ij.1 ij.2 hi)
            (fun ij hi => G'.nativeRightDerivedPostnikov_initial_below X 0 ij.1 ij.2 hi)
            pq hp hq).hom =
      ((nativeRightDerivedPostnikovSpectralSequence G X).
          nativeFiveTermInfinityPageThreeIso
            (fun ij hi => G.nativeRightDerivedPostnikov_initial_negative X ij.1 ij.2 hi)
            (fun ij hi => G.nativeRightDerivedPostnikov_initial_below X 0 ij.1 ij.2 hi)
            pq hp hq).hom ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 3 (by decide)).f pq :=
  nativeRightDerivedPostnikovInfinityPageThree_coefficient_naturality τ X
    (fun ij hi => G.nativeRightDerivedPostnikov_initial_negative X ij.1 ij.2 hi)
    (fun ij hi => G.nativeRightDerivedPostnikov_initial_below X 0 ij.1 ij.2 hi)
    (fun ij hi => G'.nativeRightDerivedPostnikov_initial_negative X ij.1 ij.2 hi)
    (fun ij hi => G'.nativeRightDerivedPostnikov_initial_below X 0 ij.1 ij.2 hi) pq hp hq

end CategoryTheory.Functor
