/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovFiveTermCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermFirstPoleNaturality

/-!
# The leading Postnikov five-term map and its coefficient square

The original graded-row definition of the leading five-term map is the
first-pole infinity inverse followed by the original first-row abutment
edge. Naturality of those two computed maps gives its coefficient square.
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

/-- **Original leading-map factorization.** The existing graded-row
map from \(E_2^{1,0}\) to \(H^1(R^+G(X))\) is the first-pole
infinity inverse followed by the original first-row abutment edge.

Source: derived here. -/
theorem nativePostnikovFiveTermFirstMap_eq_firstRowEdge
    (G : C ⥤ A) [G.Additive] (X : DerivedCategory.Plus C) [X.IsGE 0] :
    G.nativePostnikovFiveTermFirstMap X =
      ((G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermFirstPoleInfinityIso
        (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
        (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)).inv ≫
        G.nativeRightDerivedPostnikovFirstRowEdge X 0 1 (by decide) := by
  let B := G.nativeRightDerivedPostnikovFilteredObject X 1
  let e := (G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermFirstPoleInfinityIso
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  change (e.inv ≫ (G.nativeRightDerivedPostnikovFirstRowInfinityIso X 0 1 (by decide)).hom) ≫
      B.filtration.diagram.map (homOfLE (show (1 : ℤ) ≤ 2 by decide)) ≫
      B.filtration.ι.app 2 =
    e.inv ≫ (G.nativeRightDerivedPostnikovFirstRowInfinityIso X 0 1 (by decide)).hom ≫
      B.filtration.ι.app 1
  have h := B.filtration.ι.naturality (homOfLE (show (1 : ℤ) ≤ 2 by decide))
  change B.filtration.diagram.map (homOfLE (show (1 : ℤ) ≤ 2 by decide)) ≫
      B.filtration.ι.app 2 = B.filtration.ι.app 1 ≫ 𝟙 _ at h
  simpa only [Category.assoc, Category.comp_id] using
    congrArg (fun f => e.inv ≫
      (G.nativeRightDerivedPostnikovFirstRowInfinityIso X 0 1 (by decide)).hom ≫ f) h

/-- **Leading five-term coefficient square.** The original map from
\(E_2^{1,0}\) to ordinary \(H^1(R^+G(X))\) commutes with the
coefficient map of the same second page and the derived coefficient
map on the original abutment.

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermFirstMap_coefficient_naturality
    (τ : G ⟶ G') (X : DerivedCategory.Plus C) [X.IsGE 0] :
    ((nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom
        2 (by decide)).f (1, 0) ≫ G'.nativePostnikovFiveTermFirstMap X =
      G.nativePostnikovFiveTermFirstMap X ≫
        (DerivedCategory.Plus.homologyFunctor A 1).map (τ.rightDerivedFunctorPlus.app X) := by
  let φ := nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X
  let eG := (G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermFirstPoleInfinityIso
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  let eG' := (G'.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermFirstPoleInfinityIso
    (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  have h₀ := nativeFiveTermFirstPoleInfinityIso_naturality φ
    (fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
    (fun i hi => G'.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi)
    (fun j hj => G'.nativeRightDerivedPostnikov_initial_below X 0 j.1 j.2 hj)
  have hi : (φ.hom 2 (by decide)).f (1, 0) ≫ eG'.inv =
      eG.inv ≫ nativeInfinityMap φ (1, 0) := by
    have ht := congrArg (fun f => eG.inv ≫ f ≫ eG'.inv) h₀
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  have h₁ := nativeRightDerivedPostnikovFirstRowEdge_coefficient_naturality τ X 0 1 (by decide)
  rw [nativePostnikovFiveTermFirstMap_eq_firstRowEdge,
    nativePostnikovFiveTermFirstMap_eq_firstRowEdge]
  calc
    _ = ((φ.hom 2 (by decide)).f (1, 0) ≫ eG'.inv) ≫
        G'.nativeRightDerivedPostnikovFirstRowEdge X 0 1 (by decide) := by
      simp only [Category.assoc]
    _ = (eG.inv ≫ nativeInfinityMap φ (1, 0)) ≫
        G'.nativeRightDerivedPostnikovFirstRowEdge X 0 1 (by decide) := by rw [hi]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end CategoryTheory.Functor
