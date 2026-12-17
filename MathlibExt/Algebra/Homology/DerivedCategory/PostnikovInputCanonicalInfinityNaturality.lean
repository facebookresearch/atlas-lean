/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovInputImageGradeNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageNaturality

/-!
# The canonical Postnikov infinity reader under input morphisms

The actual spectral image map and the existing truncation-image map
have the same ordinary full-interval component. The native canonical
filtration isomorphism therefore transports their image-grade square,
and the original quotient projection gives the infinity reader square.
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
  (G : C ⥤ A) [G.Additive]

/-- **Original spectral-image filtered input map.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\).

Write \(\mathcal A_X^n\) for the spectral cut-image filtration on the full interval of
\(P_G(X)\), reindexed along the integer cuts and read in \(H^n(R^+G(X))\). Its grade at \(q\to
q+1\) is the cokernel of the original ordered image inclusion. For \(n\in\mathbb Z\), the map at
each cut is the native image map of \(\phi_f^n\); its underlying morphism is \(m_f^n\).

\(A_f^n:\mathcal A_X^n\to\mathcal A_Y^n,\qquad (A_f^n)_{\mathrm{underlying}}=m_f^n.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeRightDerivedPostnikovAbutmentInputMap
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    G.nativeRightDerivedPostnikovAbutmentFiltration X n ⟶
      G.nativeRightDerivedPostnikovAbutmentFiltration Y n :=
  FilteredObject.homMk
    ((DerivedCategory.Plus.homologyFunctor A n).map (G.rightDerivedFunctorPlus.map f))
    (fun q => Abelian.SpectralObject.abutmentImageCutMap
      ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f) n (q : EInt))
    (by
      intro q
      simpa only [Abelian.SpectralObject.abutmentImageUnderlyingMap,
        nativeRightDerivedPostnikovSpectralObjectMap_fullInterval, Category.comp_id,
        Category.id_comp] using
        (Abelian.SpectralObject.abutmentImageCutMap_ι
          ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f) n (q : EInt)))

/-- **Canonical image-filtration input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\).

Write \(\mathcal A_X^n\) for the spectral cut-image filtration on the full interval of
\(P_G(X)\), reindexed along the integer cuts and read in \(H^n(R^+G(X))\). Its grade at \(q\to
q+1\) is the cokernel of the original ordered image inclusion. Let
\(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for the
canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let \(F_f^n:\mathcal
F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. For \(n\in\mathbb Z\), let
\(\gamma_X^n:\mathcal A_X^n\cong\mathcal F_X^n\) be the computed equal-image isomorphism, and
\(A_f^n\) the original spectral-image filtered map.

\(A_f^n\gg\gamma_Y^n=\gamma_X^n\gg F_f^n.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalFiltrationIso_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (n : ℤ) :
    nativeRightDerivedPostnikovAbutmentInputMap G f n ≫
        (G.nativeRightDerivedPostnikovCanonicalFiltrationIso Y n).hom =
      (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X n).hom ≫
        G.nativeRightDerivedPostnikovFilteredMap f n := by
  apply FilteredObject.hom_ext
  change (DerivedCategory.Plus.homologyFunctor A n).map (G.rightDerivedFunctorPlus.map f) ≫
      𝟙 _ = 𝟙 _ ≫ (DerivedCategory.Plus.homologyFunctor A n).map (G.rightDerivedFunctorPlus.map f)
  simp only [Category.comp_id, Category.id_comp]

section Infinity

variable [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]

/-- **Canonical infinity-grade input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\) lie in \(D^{\ge a}\),
and take \(p,q\in\mathbb Z\) with \(p\ge0\), \(q\ge a\), and \(n=p+q\). Their shared support
earns the zero outside intervals of the native diagonal window.

Let \(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for
the canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let
\(F_f^n:\mathcal F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. Let
\(\zeta_X^{p,q}(a):E_{G,\infty}^{p,q}(X)\cong\operatorname{gr}_{q,q+1}\mathcal F_X^n\) be the
computed canonical image-grade comparison. The map \(\operatorname{gr}(F_f^n)\) is the cokernel
map of the original cut transition square.

\(E_\infty(\varphi_f)^{p,q}\gg\zeta_Y^{p,q}(a)=\zeta_X^{p,q}(a)\gg\operatorname{gr}(F_f^n).\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityCanonicalGradeIso_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, q) ≫
        (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso Y a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq).hom ≫
        FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
          (G.nativeRightDerivedPostnikovFilteredMap f (p + q)) := by
  let φ := (nativeRightDerivedPostnikovSpectralObjectFunctor G).map f
  let U := FilteredObject.gradedPieceFunctor (homOfLE (show q ≤ q + 1 by omega))
  have h₀ := nativeRightDerivedPostnikovInfinityImageGradeIso_input_naturality G f a p q hp hq
  have hc := congrArg (fun k => U.map k)
    (nativeRightDerivedPostnikovCanonicalFiltrationIso_input_naturality G f (p + q))
  have h₁ : FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
      (nativeRightDerivedPostnikovAbutmentInputMap G f (p + q)) ≫
      (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso Y (p + q))).hom =
    (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom ≫
      FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
        (G.nativeRightDerivedPostnikovFilteredMap f (p + q)) := by
    simpa only [Functor.map_comp] using hc
  change nativeInfinityMap (φ.nativeSpectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological)
      (p, q) ≫ ((G.nativeRightDerivedPostnikovInfinityImageGradeIso Y a p q hp hq).hom ≫
        (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso Y (p + q))).hom) =
    ((G.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
      (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso X (p + q))).hom) ≫
      FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
        (G.nativeRightDerivedPostnikovFilteredMap f (p + q))
  calc
    _ = (nativeInfinityMap (φ.nativeSpectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological)
        (p, q) ≫ (G.nativeRightDerivedPostnikovInfinityImageGradeIso Y a p q hp hq).hom) ≫
        (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso Y (p + q))).hom := by
      simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovInfinityImageGradeIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.stableIntervalImageGradeMap φ (p + q)
          (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) ≫
        (U.mapIso (G.nativeRightDerivedPostnikovCanonicalFiltrationIso Y (p + q))).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Canonical level-to-infinity input square.** Let \(C,A\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in D^+(C)\), and
\(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and well-powered and has
wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the original native
cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the sequence map of
\(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\) lie in \(D^{\ge a}\),
and take \(p,q\in\mathbb Z\) with \(p\ge0\), \(q\ge a\), and \(n=p+q\). Their shared support
earns the zero outside intervals of the native diagonal window.

Let \(I_X^n(q)=\operatorname{im}(H^n(R^+G(\tau^{<q}X\to X)))\), and write \(\mathcal F_X^n\) for
the canonical image-filtered object with underlying object \(H^n(R^+G(X))\). Let
\(F_f^n:\mathcal F_X^n\to\mathcal F_Y^n\) be the original truncation-image map. Define
\(\rho_X^{p,q}(a)=\pi_{I_X^n(q)\to I_X^n(q+1)}\gg(\zeta_X^{p,q}(a))^{-1}:I_X^n(q+1)\to
E_{G,\infty}^{p,q}(X)\), using the original quotient projection and computed canonical grade
inverse.

\(F_f^n(q+1)\gg\rho_Y^{p,q}(a)=\rho_X^{p,q}(a)\gg E_\infty(\varphi_f)^{p,q}.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovCanonicalInfinityReader_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    (G.nativeRightDerivedPostnikovFilteredMap f (p + q)).natTrans.app (q + 1) ≫
        G.nativeRightDerivedPostnikovCanonicalInfinityReader Y a p q hp hq =
      G.nativeRightDerivedPostnikovCanonicalInfinityReader X a p q hp hq ≫
        nativeInfinityMap
          (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
            Abelian.SpectralObject.coreE₂Cohomological) (p, q) := by
  let eX := G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso X a p q hp hq
  let eY := G.nativeRightDerivedPostnikovInfinityCanonicalGradeIso Y a p q hp hq
  let m := nativeInfinityMap
    (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
      Abelian.SpectralObject.coreE₂Cohomological) (p, q)
  let d := FilteredObject.gradedPieceMap (homOfLE (show q ≤ q + 1 by omega))
    (G.nativeRightDerivedPostnikovFilteredMap f (p + q))
  have h := nativeRightDerivedPostnikovInfinityCanonicalGradeIso_input_naturality G f a p q hp hq
  have hi : d ≫ eY.inv = eX.inv ≫ m := by
    have ht := congrArg (fun k => eX.inv ≫ k ≫ eY.inv) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  have hπ := FilteredObject.gradedPieceMap_π (homOfLE (show q ≤ q + 1 by omega))
    (G.nativeRightDerivedPostnikovFilteredMap f (p + q))
  unfold nativeRightDerivedPostnikovCanonicalInfinityReader
  calc
    _ = ((G.nativeRightDerivedPostnikovFilteredMap f (p + q)).natTrans.app (q + 1) ≫
        cokernel.π ((G.nativeRightDerivedPostnikovFilteredObject Y (p + q)).filtration.diagram.map
          (homOfLE (show q ≤ q + 1 by omega)))) ≫ eY.inv := by simp only [Category.assoc]
    _ = (cokernel.π ((G.nativeRightDerivedPostnikovFilteredObject X (p + q)).filtration.diagram.map
        (homOfLE (show q ≤ q + 1 by omega))) ≫ d) ≫ eY.inv := by rw [← hπ]
    _ = _ := by rw [Category.assoc, hi]; simp only [Category.assoc]

end Infinity

end CategoryTheory.Functor
