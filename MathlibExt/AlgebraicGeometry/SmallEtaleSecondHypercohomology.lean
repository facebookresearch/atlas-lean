/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologyStableEdges
public import MathlibExt.AlgebraicGeometry.SmallEtaleBoundedTotalDerivedSections

meta import Lean.Elab.Tactic.Omega

/-!
# The bounded-below second étale hypercohomology spectral sequence

The functor is global sections of abelian sheaves on the original small étale
site. The same Postnikov spectral object gives page two, the finite cohomology
filtration, and naturality. Its abutment is `Hⁿ(R⁺Γ K)` and the previously
constructed whole-complex comparison identifies it with `Hⁿ(RΓ K)`.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u v wS wA

namespace MathlibExt.AlgebraicGeometry

variable (X : Scheme.{u})
variable [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
variable [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- The second spectral sequence uses the original global-sections functor and Postnikov object. -/
abbrev smallEtaleSecondHypercohomologySpectralSequence
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) :=
  Functor.secondHypercohomologySpectralSequence (smallEtaleGlobalSections.{u, v} X) K

/-- Its page-two term is the actual ordinary derived global sections of the cohomology sheaf. -/
def smallEtaleSecondHypercohomologyPageTwoIso
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) (p : ℕ) (q : ℤ) :
    ((smallEtaleSecondHypercohomologySpectralSequence.{u, v, wS, wA} X K).page 2).X
        ((p : ℤ), q) ≅
      ((smallEtaleGlobalSections.{u, v} X).rightDerived p).obj
        ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbSheaves.{u, v} X) q).obj K) :=
  Functor.secondHypercohomologyPageTwoIso (smallEtaleGlobalSections.{u, v} X) K p q

/-- Finite stabilization identifies the page with the actual `R⁺Γ` cohomology grade. -/
def smallEtaleSecondHypercohomologyStablePageIso
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) (a : ℤ) [K.IsGE a]
    (p q r : ℤ) (hr : Functor.secondHypercohomologyStabilizationIndex p q a ≤ r) :
    ((smallEtaleSecondHypercohomologySpectralSequence.{u, v, wS, wA} X K).page r (by
      dsimp [Functor.secondHypercohomologyStabilizationIndex] at hr; omega)).X (p, q) ≅
      Functor.secondHypercohomologyGraded (smallEtaleGlobalSections.{u, v} X) K (p + q) q :=
  Functor.secondHypercohomologyStablePageIso (smallEtaleGlobalSections.{u, v} X) K a p q r hr

/-- The actual abutment is identified with total-derived global-sections cohomology. -/
def smallEtaleSecondHypercohomologyTotalAbutmentIso
    (K : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)) (n : ℤ) :
    (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).obj K ≅
      (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).obj K :=
  (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).app K

/-- The input morphism acts through the same native spectral-sequence functor. -/
def smallEtaleSecondHypercohomologyMap
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) :
    smallEtaleSecondHypercohomologySpectralSequence.{u, v, wS, wA} X K ⟶
      smallEtaleSecondHypercohomologySpectralSequence.{u, v, wS, wA} X L :=
  (Functor.secondHypercohomologySpectralSequenceFunctor
    (smallEtaleGlobalSections.{u, v} X)).map f

/-- The page-two reader commutes with the actual cohomology-sheaf map. -/
@[reassoc]
theorem smallEtaleSecondHypercohomologyPageTwoIso_naturality
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) (p : ℕ) (q : ℤ) :
    ((smallEtaleSecondHypercohomologyMap.{u, v, wS, wA} X f).hom 2 le_rfl).f ((p : ℤ), q) ≫
        (smallEtaleSecondHypercohomologyPageTwoIso.{u, v, wS, wA} X L p q).hom =
      (smallEtaleSecondHypercohomologyPageTwoIso.{u, v, wS, wA} X K p q).hom ≫
        ((smallEtaleGlobalSections.{u, v} X).rightDerived p).map
          ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbSheaves.{u, v} X) q).map f) :=
  Functor.secondHypercohomologyPageTwoIso_naturality (smallEtaleGlobalSections.{u, v} X) f p q

/-- The stable page and actual filtration-grade comparison uses the same original input map. -/
theorem smallEtaleSecondHypercohomologyStablePageIso_naturality
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L)
    (a : ℤ) [K.IsGE a] [L.IsGE a] (p q r : ℤ)
    (hr : Functor.secondHypercohomologyStabilizationIndex p q a ≤ r) :
    ((smallEtaleSecondHypercohomologyMap.{u, v, wS, wA} X f).hom r (by
        dsimp [Functor.secondHypercohomologyStabilizationIndex] at hr; omega)).f (p, q) ≫
        (smallEtaleSecondHypercohomologyStablePageIso.{u, v, wS, wA} X L a p q r hr).hom =
      (smallEtaleSecondHypercohomologyStablePageIso.{u, v, wS, wA} X K a p q r hr).hom ≫
        Functor.secondHypercohomologyGradedMap (smallEtaleGlobalSections.{u, v} X) f (p + q) q :=
  Functor.secondHypercohomologyStablePageIso_naturality
    (smallEtaleGlobalSections.{u, v} X) f a p q r hr

/-- The total-derived abutment comparison preserves that same input morphism. -/
@[reassoc]
theorem smallEtaleSecondHypercohomologyTotalAbutmentIso_naturality
    {K L : DerivedCategory.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) (n : ℤ) :
    (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).map f ≫
        (smallEtaleSecondHypercohomologyTotalAbutmentIso.{u, v, wS, wA} X L n).hom =
      (smallEtaleSecondHypercohomologyTotalAbutmentIso.{u, v, wS, wA} X K n).hom ≫
        (smallEtaleHypercohomologyTotal.{u, v, wS, wA} X n).map f :=
  smallEtaleHypercohomologyComparison_naturality.{u, v, wS, wA} X n f

end MathlibExt.AlgebraicGeometry
