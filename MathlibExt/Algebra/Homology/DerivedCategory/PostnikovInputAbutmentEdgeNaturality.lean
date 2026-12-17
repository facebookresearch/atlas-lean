/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovInputCanonicalInfinityNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityEdges

/-!
# The original Postnikov abutment edges under input morphisms

The first-row image inclusion and zero-column infinity quotient retain
the actual map \(H^n(R^+G(f))\). Their squares use the original
canonical infinity reader, native zero-source grade chart, and native
full-cut inclusion comparison.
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

/-- **Original first-row image chart input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\in D^{\ge a}\), and let
\(p\ge0\) be an integer. Set \(n=p+a\).

Let \(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for
the canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let
\(F_f^n:\mathcal F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. The zero term
\(I_X^n(a)\) gives the computed first-row comparison \(u_X^{p,a}:E_{G,\infty}^{p,a}(X)\cong
I_X^n(a+1)\); define \(u_Y^{p,a}\) in the same way.

\(E_\infty(\varphi_f)^{p,a}\gg u_Y^{p,a}=u_X^{p,a}\gg F_f^n(a+1).\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFirstRowInfinityIso_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, a) ≫
        (G.nativeRightDerivedPostnikovFirstRowInfinityIso Y a p hp).hom =
      (G.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom ≫
        (G.nativeRightDerivedPostnikovFilteredMap f (p + a)).natTrans.app (a + 1) := by
  have h₀ := nativeRightDerivedPostnikovInfinityCanonicalGradeIso_input_naturality
    G f a p a hp le_rfl
  have h₁ := FilteredObject.zeroSourceGradedPieceIso_coefficient
    (homOfLE (show a ≤ a + 1 by omega)) (G.nativeRightDerivedPostnikovFilteredMap f (p + a))
    (G.nativeRightDerivedPostnikovFilteredObject_isZero X a (p + a) a le_rfl)
    (G.nativeRightDerivedPostnikovFilteredObject_isZero Y a (p + a) a le_rfl)
  unfold nativeRightDerivedPostnikovFirstRowInfinityIso
  simp only [Iso.trans_hom]
  calc
    _ = (nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, a) ≫
        (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso Y a p a hp le_rfl).hom) ≫
        (FilteredObject.zeroSourceGradedPieceIso (homOfLE (show a ≤ a + 1 by omega))
          (G.nativeRightDerivedPostnikovFilteredObject Y (p + a))
          (G.nativeRightDerivedPostnikovFilteredObject_isZero Y a (p + a) a le_rfl)).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p a hp le_rfl).hom ≫
        FilteredObject.gradedPieceMap (homOfLE (show a ≤ a + 1 by omega))
          (G.nativeRightDerivedPostnikovFilteredMap f (p + a))) ≫
        (FilteredObject.zeroSourceGradedPieceIso (homOfLE (show a ≤ a + 1 by omega))
          (G.nativeRightDerivedPostnikovFilteredObject Y (p + a))
          (G.nativeRightDerivedPostnikovFilteredObject_isZero Y a (p + a) a le_rfl)).hom := by
      rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original first-row ordinary edge input square.** Let \(C,A\) be abelian categories with
derived categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in
D^+(C)\), and \(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and
well-powered and has wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the
original native cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the
sequence map of \(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\in D^{\ge
a}\), and let \(p\ge0\) be an integer. Set \(n=p+a\).

Let \(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for
the canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let
\(F_f^n:\mathcal F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. Let
\(l_X^{p,a}:E_{G,\infty}^{p,a}(X)\to H^n(R^+G(X))\) be the computed first-row image comparison
followed by the original image inclusion at \(a+1\).

\(E_\infty(\varphi_f)^{p,a}\gg l_Y^{p,a}=l_X^{p,a}\gg m_f^n.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFirstRowEdge_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a]
    (p : ℤ) (hp : 0 ≤ p) :
    nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, a) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge Y a p hp =
      G.nativeRightDerivedPostnikovFirstRowEdge X a p hp ≫
        (DerivedCategory.Plus.homologyFunctor A (p + a)).map (G.rightDerivedFunctorPlus.map f) := by
  have h₀ := nativeRightDerivedPostnikovFirstRowInfinityIso_input_naturality G f a p hp
  have h₁ := (G.nativeRightDerivedPostnikovFilteredMap f (p + a)).comm (a + 1)
  unfold nativeRightDerivedPostnikovFirstRowEdge
  calc
    _ = (nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, a) ≫
        (G.nativeRightDerivedPostnikovFirstRowInfinityIso Y a p hp).hom) ≫
        (G.nativeRightDerivedPostnikovFilteredObject Y (p + a)).filtration.ι.app (a + 1) := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovFirstRowInfinityIso X a p hp).hom ≫
        (G.nativeRightDerivedPostnikovFilteredMap f (p + a)).natTrans.app (a + 1)) ≫
        (G.nativeRightDerivedPostnikovFilteredObject Y (p + a)).filtration.ι.app (a + 1) := by
      rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original zero-column ordinary edge input square.** Let \(C,A\) be abelian categories with
derived categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in
D^+(C)\), and \(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and
well-powered and has wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the
original native cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the
sequence map of \(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\in D^{\ge
a}\), and let \(q\ge a\) be an integer.

Let \(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for
the canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let
\(F_f^n:\mathcal F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. The full cut
\(I_X^q(q+1)\to H^q(R^+G(X))\) is an isomorphism. Define \(e_X^{0,q}:H^q(R^+G(X))\to
E_{G,\infty}^{0,q}(X)\) as its inverse followed by the original canonical infinity quotient
reader.

\(m_f^q\gg e_Y^{0,q}=e_X^{0,q}\gg E_\infty(\varphi_f)^{0,q}.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovZeroColumnEdge_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a q : ℤ) [X.IsGE a] [Y.IsGE a] (hq : a ≤ q) :
    (DerivedCategory.Plus.homologyFunctor A q).map (G.rightDerivedFunctorPlus.map f) ≫
        G.nativeRightDerivedPostnikovZeroColumnEdge Y a q hq =
      G.nativeRightDerivedPostnikovZeroColumnEdge X a q hq ≫
        nativeInfinityMap
          (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
            Abelian.SpectralObject.coreE₂Cohomological) (0, q) := by
  let eX := G.nativeRightDerivedPostnikovZeroColumnUpperIso X q
  let eY := G.nativeRightDerivedPostnikovZeroColumnUpperIso Y q
  have h₀ := G.nativeRightDerivedPostnikovFilteredObjectFullIso_naturality f q (q + 1) (by omega)
  have hi : (DerivedCategory.Plus.homologyFunctor A q).map (G.rightDerivedFunctorPlus.map f) ≫
      eY.inv = eX.inv ≫ (G.nativeRightDerivedPostnikovFilteredMap f q).natTrans.app (q + 1) := by
    have ht := congrArg (fun k => eX.inv ≫ k ≫ eY.inv) h₀
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  have h₁ : (G.nativeRightDerivedPostnikovFilteredMap f q).natTrans.app (q + 1) ≫
      G.nativeRightDerivedPostnikovZeroColumnInfinityReader Y a q hq =
    G.nativeRightDerivedPostnikovZeroColumnInfinityReader X a q hq ≫
      nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (0, q) := by
    simpa only [zero_add, nativeRightDerivedPostnikovZeroColumnInfinityReader] using
      nativeRightDerivedPostnikovCanonicalInfinityReader_input_naturality G f a 0 q le_rfl hq
  unfold nativeRightDerivedPostnikovZeroColumnEdge
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor A q).map (G.rightDerivedFunctorPlus.map f) ≫
        eY.inv) ≫
        G.nativeRightDerivedPostnikovZeroColumnInfinityReader Y a q hq := by
      simp only [Category.assoc]
    _ = (eX.inv ≫ (G.nativeRightDerivedPostnikovFilteredMap f q).natTrans.app (q + 1)) ≫
        G.nativeRightDerivedPostnikovZeroColumnInfinityReader Y a q hq := by rw [hi]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

end CategoryTheory.Functor
