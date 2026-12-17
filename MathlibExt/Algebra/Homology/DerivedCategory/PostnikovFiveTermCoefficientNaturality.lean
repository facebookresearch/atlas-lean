/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovAbutmentEdgeCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovOrdinaryE2CoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovFiveTermMiddle
public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermIntrinsicEdgeNaturality

/-!
# Coefficient squares of the Postnikov transgression row

The two maps adjoining the original second-page differential commute
with coefficient transformations. The proof retains the ordinary
cohomology abutment maps and the intrinsic infinity inclusion and
projection, then uses the existing ordinary second-page reader.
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
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  {G G' : C ⥤ A} [G.Additive] [G'.Additive]

/-- **Degree-one transgression edge coefficient square.** For an
input supported in nonnegative degrees, the original map from
\(H^1(R^+G(X))\) to \(E_2^{0,1}\) commutes with the coefficient
transformation through its original infinity quotient and inclusion.

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermDegreeOneMap_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) [X.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor A 1).map (τ.rightDerivedFunctorPlus.app X) ≫
        G'.nativePostnikovFiveTermDegreeOneMap X =
      G.nativePostnikovFiveTermDegreeOneMap X ≫
        ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
          2 (by decide)).f (0, 1) := by
  have h₀ := nativeRightDerivedPostnikovZeroColumnEdge_coefficient_naturality
    τ X 0 1 (by decide)
  have h₁ := nativeFiveTermKernelInclusion_naturality
    (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
    (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  unfold nativePostnikovFiveTermDegreeOneMap
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor A 1).map (τ.rightDerivedFunctorPlus.app X) ≫
        G'.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide)) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermKernelInclusion
          (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
          (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj) := by
      simp only [Category.assoc]
    _ = (G.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide) ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (0, 1)) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermKernelInclusion
          (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
          (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj) := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Degree-two transgression edge coefficient square.** The
original map from \(E_2^{2,0}\) to \(H^2(R^+G(X))\) commutes with
the coefficient transformation through its infinity cokernel
projection and original first-row inclusion edge.

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermDegreeTwoMap_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) [X.IsGE 0] :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
        2 (by decide)).f (2, 0) ≫ G'.nativePostnikovFiveTermDegreeTwoMap X =
      G.nativePostnikovFiveTermDegreeTwoMap X ≫
        (DerivedCategory.Plus.homologyFunctor A 2).map (τ.rightDerivedFunctorPlus.app X) := by
  have h₀ := nativeFiveTermCokernelProjection_naturality
    (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X)
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
    (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  have h₁ := nativeRightDerivedPostnikovFirstRowEdge_coefficient_naturality τ X 0 2 (by decide)
  unfold nativePostnikovFiveTermDegreeTwoMap
  calc
    _ = (((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
        2 (by decide)).f (2, 0) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermCokernelProjection
          (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
          (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)) ≫
        G'.nativeRightDerivedPostnikovFirstRowEdge X 0 2 (by decide) := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermCokernelProjection
        (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
        (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj) ≫
        nativeInfinityMap (nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (2, 0)) ≫
        G'.nativeRightDerivedPostnikovFirstRowEdge X 0 2 (by decide) := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Ordinary second-page transgression coefficient square.** The
same \(d_2\) map, transported through the existing ordinary readers,
commutes with \(R^0\tau_{H^1X}\) and \(R^2\tau_{H^0X}\).

Source: derived here. -/
@[reassoc]
theorem nativePostnikovOrdinaryTransgression_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) :
    (τ.rightDerived 0).app ((DerivedCategory.Plus.homologyFunctor C 1).obj X) ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 0 1).inv ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom =
      ((G.nativeRightDerivedPostnikovOrdinaryE2Iso X 0 1).inv ≫
        (G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        (G.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom) ≫
        (τ.rightDerived 2).app ((DerivedCategory.Plus.homologyFunctor C 0).obj X) := by
  let φ := nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X
  let eG := G.nativeRightDerivedPostnikovOrdinaryE2Iso X 0 1
  let eG' := G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 0 1
  have h₀ := nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient_naturality τ X 0 1
  have h₂ := nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient_naturality τ X 2 0
  have hi : (τ.rightDerived 0).app ((DerivedCategory.Plus.homologyFunctor C 1).obj X) ≫ eG'.inv =
      eG.inv ≫ (φ.hom 2 (by decide)).f (0, 1) := by
    have ht := congrArg (fun f => eG.inv ≫ f ≫ eG'.inv) h₀
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  calc
    _ = ((τ.rightDerived 0).app ((DerivedCategory.Plus.homologyFunctor C 1).obj X) ≫ eG'.inv) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom := by simp only [Category.assoc]
    _ = (eG.inv ≫ (φ.hom 2 (by decide)).f (0, 1)) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom := by rw [hi]
    _ = eG.inv ≫ ((φ.hom 2 (by decide)).f (0, 1) ≫
        (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression) ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom := by simp only [Category.assoc]
    _ = eG.inv ≫ ((G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        (φ.hom 2 (by decide)).f (2, 0)) ≫
        (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom := by
      rw [φ.nativeFiveTermTransgression_naturality]
    _ = eG.inv ≫ (G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermTransgression ≫
        ((φ.hom 2 (by decide)).f (2, 0) ≫
          (G'.nativeRightDerivedPostnikovOrdinaryE2Iso X 2 0).hom) := by
      simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

end CategoryTheory.Functor
