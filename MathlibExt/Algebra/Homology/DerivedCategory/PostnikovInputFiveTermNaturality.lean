/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovInputAbutmentEdgeNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovFiveTermLeadingCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.FiveTermIntrinsicEdgeNaturality

/-!
# The original five-term maps under input morphisms

An actual input map gives the native spectral-sequence map of the
fixed coefficient functor. Its first-pole, kernel and cokernel squares
combine with the original abutment edges to retain all three five-term
maps and the signed second-page differential.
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
  (G : C ⥤ A) [G.Additive]

private def hNeg (X : DerivedCategory.Plus C) :
    ∀ i : ℤ × ℤ, i.1 < 0 →
      IsZero (((G.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X i) :=
  fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi

private def hLow (X : DerivedCategory.Plus C) [X.IsGE 0] :
    ∀ i : ℤ × ℤ, i.2 < 0 →
      IsZero (((G.nativeRightDerivedPostnikovSpectralSequence X).page 2 (by decide)).X i) :=
  fun i hi => G.nativeRightDerivedPostnikov_initial_below X 0 i.1 i.2 hi

/-- **Original leading five-term input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map.

Assume both \(X,Y\in D^{\ge0}\). Use the original maps \(l_X:E_{G,2}^{1,0}(X)\to H^1(R^+G(X))\),
\(a_X:H^1(R^+G(X))\to E_{G,2}^{0,1}(X)\), and \(b_X:E_{G,2}^{2,0}(X)\to H^2(R^+G(X))\), and the
corresponding maps for \(Y\). The original sequence map \(\varphi_f\) acts on the same second
page and genuine first pole.

\((\varphi_f)_2^{1,0}\gg l_Y=l_X\gg m_f^1.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermFirstMap_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) [X.IsGE 0] [Y.IsGE 0] :
    ((((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
        Abelian.SpectralObject.coreE₂Cohomological).hom 2 (by decide)).f (1, 0) ≫
        G.nativePostnikovFiveTermFirstMap Y =
      G.nativePostnikovFiveTermFirstMap X ≫
        (DerivedCategory.Plus.homologyFunctor A 1).map (G.rightDerivedFunctorPlus.map f) := by
  let φ := ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological
  let eX := (G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermFirstPoleInfinityIso
    (hNeg G X) (hLow G X)
  let eY := (G.nativeRightDerivedPostnikovSpectralSequence Y).nativeFiveTermFirstPoleInfinityIso
    (hNeg G Y) (hLow G Y)
  have h₀ := nativeFiveTermFirstPoleInfinityIso_naturality φ
    (hNeg G X) (hLow G X) (hNeg G Y) (hLow G Y)
  have hi : (φ.hom 2 (by decide)).f (1, 0) ≫ eY.inv =
      eX.inv ≫ nativeInfinityMap φ (1, 0) := by
    have ht := congrArg (fun k => eX.inv ≫ k ≫ eY.inv) h₀
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  have h₁ := nativeRightDerivedPostnikovFirstRowEdge_input_naturality G f 0 1 (by decide)
  rw [nativePostnikovFiveTermFirstMap_eq_firstRowEdge,
    nativePostnikovFiveTermFirstMap_eq_firstRowEdge]
  calc
    _ = ((φ.hom 2 (by decide)).f (1, 0) ≫ eY.inv) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge Y 0 1 (by decide) := by simp only [Category.assoc]
    _ = (eX.inv ≫ nativeInfinityMap φ (1, 0)) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge Y 0 1 (by decide) := by rw [hi]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-one five-term input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map.

Assume both \(X,Y\in D^{\ge0}\). Use the original maps \(l_X:E_{G,2}^{1,0}(X)\to H^1(R^+G(X))\),
\(a_X:H^1(R^+G(X))\to E_{G,2}^{0,1}(X)\), and \(b_X:E_{G,2}^{2,0}(X)\to H^2(R^+G(X))\), and the
corresponding maps for \(Y\). The degree-one edge is the original zero-column infinity quotient
followed by its native kernel inclusion.

\(m_f^1\gg a_Y=a_X\gg(\varphi_f)_2^{0,1}.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermDegreeOneMap_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) [X.IsGE 0] [Y.IsGE 0] :
    (DerivedCategory.Plus.homologyFunctor A 1).map (G.rightDerivedFunctorPlus.map f) ≫
        G.nativePostnikovFiveTermDegreeOneMap Y =
      G.nativePostnikovFiveTermDegreeOneMap X ≫
        ((((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological).hom 2 (by decide)).f (0, 1) := by
  let φ := ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological
  have h₀ := nativeRightDerivedPostnikovZeroColumnEdge_input_naturality G f 0 1 (by decide)
  have h₁ := nativeFiveTermKernelInclusion_naturality φ
    (hNeg G X) (hLow G X) (hNeg G Y) (hLow G Y)
  unfold nativePostnikovFiveTermDegreeOneMap
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor A 1).map (G.rightDerivedFunctorPlus.map f) ≫
        G.nativeRightDerivedPostnikovZeroColumnEdge Y 0 1 (by decide)) ≫
        (G.nativeRightDerivedPostnikovSpectralSequence Y).nativeFiveTermKernelInclusion
          (hNeg G Y) (hLow G Y) := by simp only [Category.assoc]
    _ = (G.nativeRightDerivedPostnikovZeroColumnEdge X 0 1 (by decide) ≫
        nativeInfinityMap φ (0, 1)) ≫
        (G.nativeRightDerivedPostnikovSpectralSequence Y).nativeFiveTermKernelInclusion
          (hNeg G Y) (hLow G Y) := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-two five-term input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map.

Assume both \(X,Y\in D^{\ge0}\). Use the original maps \(l_X:E_{G,2}^{1,0}(X)\to H^1(R^+G(X))\),
\(a_X:H^1(R^+G(X))\to E_{G,2}^{0,1}(X)\), and \(b_X:E_{G,2}^{2,0}(X)\to H^2(R^+G(X))\), and the
corresponding maps for \(Y\). The degree-two edge is the original native cokernel projection
followed by the first-row ordinary image inclusion.

\((\varphi_f)_2^{2,0}\gg b_Y=b_X\gg m_f^2.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativePostnikovFiveTermDegreeTwoMap_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) [X.IsGE 0] [Y.IsGE 0] :
    ((((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
        Abelian.SpectralObject.coreE₂Cohomological).hom 2 (by decide)).f (2, 0) ≫
        G.nativePostnikovFiveTermDegreeTwoMap Y =
      G.nativePostnikovFiveTermDegreeTwoMap X ≫
        (DerivedCategory.Plus.homologyFunctor A 2).map (G.rightDerivedFunctorPlus.map f) := by
  let φ := ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological
  have h₀ := nativeFiveTermCokernelProjection_naturality φ
    (hNeg G X) (hLow G X) (hNeg G Y) (hLow G Y)
  have h₁ := nativeRightDerivedPostnikovFirstRowEdge_input_naturality G f 0 2 (by decide)
  unfold nativePostnikovFiveTermDegreeTwoMap
  calc
    _ = ((φ.hom 2 (by decide)).f (2, 0) ≫
        (G.nativeRightDerivedPostnikovSpectralSequence Y).nativeFiveTermCokernelProjection
          (hNeg G Y) (hLow G Y)) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge Y 0 2 (by decide) := by simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovSpectralSequence X).nativeFiveTermCokernelProjection
        (hNeg G X) (hLow G X) ≫ nativeInfinityMap φ (2, 0)) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge Y 0 2 (by decide) := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end CategoryTheory.Functor
