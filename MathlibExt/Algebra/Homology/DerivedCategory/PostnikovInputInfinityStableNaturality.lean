/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.SupportedInfinityStableNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovInfinityWindow

/-!
# The original Postnikov infinity comparison under input morphisms

For two inputs with the same lower support, the native spectral-object
map acts on the original infinity-to-stable-interval comparison. The
general spectral-object square applies after earning the two zero
outside intervals from the native Postnikov support statements.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.SpectralSequence CategoryTheory.ComposableArrows

namespace CategoryTheory.Functor

universe uC vC wC uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  (G : C ⥤ A) [G.Additive]

/-- **Original input-morphism infinity stable-interval square.** Let \(C,A\) be abelian categories
with derived categories and enough injectives in \(C\). Let \(G:C\to A\) be additive, \(X,Y\in
D^+(C)\), and \(f:X\to Y\). Put \(m_f^n=H^n(R^+G(f))\). Assume \(A\) is locally small and
well-powered and has wide pullbacks and coproducts at its hom universe. Let \(E_G(X)\) be the
original native cohomological Postnikov sequence starting at page two, and \(\varphi_f\) the
sequence map of \(\phi_f=P_G(f)\), the original spectral-object map. Assume both \(X,Y\) lie in
\(D^{\ge a}\), and take \(p,q\in\mathbb Z\) with \(p\ge0\), \(q\ge a\), and \(n=p+q\). Their
shared support earns the zero outside intervals of the native diagonal window.

Let \(\nu_X^{p,q}(a):E_{G,\infty}^{p,q}(X)\cong E_{P_G(X)}^n(\bot,q,q+1,\top)\) be the computed
finite-page and endpoint comparison. Here \(E^n(\phi_f)\) is the induced native homology map on
this same four-cut spectral interval.

\(E_\infty(\varphi_f)^{p,q}\gg\nu_Y^{p,q}(a)=\nu_X^{p,q}(a)\gg E^n(\phi_f)_{\bot,q,q+1,\top}.\)

For \(V\in D^+(C)\), let \(P_G(V)\) be the original fixed-\(G\) Postnikov spectral object formed
from the canonical truncation intervals of \(V\) and \(R^+G\), and let \(E_G(V)=E(P_G(V))\) be
its native cohomological sequence starting at page two. The spectral-object map is
\(\phi_f=P_G(f)\), with induced sequence map \(\varphi_f=E(\phi_f)\). Its degree-\(n\) interval
component is \((\phi_f^n)_{i,j}=H^n(R^+G(\omega_{i,j}(f)))\), where \(\omega_{i,j}(V)=\tau^{\ge
i}(\tau^{<j}V)\) for extended integer cuts \(i,j\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeRightDerivedPostnikovInfinityStableIso_input_naturality
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) (a : ℤ) [X.IsGE a] [Y.IsGE a]
    (p q : ℤ) (hp : 0 ≤ p) (hq : a ≤ q) :
    nativeInfinityMap
        (((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f).nativeSpectralSequenceMap
          Abelian.SpectralObject.coreE₂Cohomological) (p, q) ≫
        (G.nativeRightDerivedPostnikovInfinityStableIso Y a p q hp hq).hom =
      (G.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq).hom ≫
        Abelian.SpectralObject.Hom.EMap ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f)
          (homOfLE (show (⊥ : EInt) ≤ (q : EInt) from bot_le))
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
          (homOfLE (show ((q + 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top))
          (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega) := by
  let r : ℤ := 2 + ((p + q - a).toNat : ℤ)
  let S := G.nativeRightDerivedPostnikovSpectralObject X
  let T := G.nativeRightDerivedPostnikovSpectralObject Y
  have hLX : IsZero ((S.H (p + q + 1)).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((q - r + 2 : ℤ) : EInt) from bot_le)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_upper_le X a
      (⊥ : EInt) ((q - r + 2 : ℤ) : EInt) bot_le
      (by simp; dsimp only [r]; omega) (p + q + 1)
  have hLY : IsZero ((T.H (p + q + 1)).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((q - r + 2 : ℤ) : EInt) from bot_le)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_upper_le Y a
      (⊥ : EInt) ((q - r + 2 : ℤ) : EInt) bot_le
      (by simp; dsimp only [r]; omega) (p + q + 1)
  have hUX : IsZero ((S.H (p + q - 1)).obj
      (mk₁ (homOfLE (show ((q + r - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_degree_lt X
      ((q + r - 1 : ℤ) : EInt) (⊤ : EInt) le_top (p + q - 1)
      (by simp; dsimp only [r]; omega)
  have hUY : IsZero ((T.H (p + q - 1)).obj
      (mk₁ (homOfLE (show ((q + r - 1 : ℤ) : EInt) ≤ (⊤ : EInt) from le_top)))) :=
    G.nativeRightDerivedPostnikov_H_isZero_of_degree_lt Y
      ((q + r - 1 : ℤ) : EInt) (⊤ : EInt) le_top (p + q - 1)
      (by simp; dsimp only [r]; omega)
  let hNX : ∀ i : ℤ × ℤ, i.1 < 0 → IsZero ((S.E₂SpectralSequence.page 2).X i) :=
    fun i hi => G.nativeRightDerivedPostnikov_initial_negative X i.1 i.2 hi
  let hNY : ∀ i : ℤ × ℤ, i.1 < 0 → IsZero ((T.E₂SpectralSequence.page 2).X i) :=
    fun i hi => G.nativeRightDerivedPostnikov_initial_negative Y i.1 i.2 hi
  let hBX : ∀ i : ℤ × ℤ, i.2 < a → IsZero ((S.E₂SpectralSequence.page 2).X i) :=
    fun i hi => G.nativeRightDerivedPostnikov_initial_below X a i.1 i.2 hi
  let hBY : ∀ i : ℤ × ℤ, i.2 < a → IsZero ((T.E₂SpectralSequence.page 2).X i) :=
    fun i hi => G.nativeRightDerivedPostnikov_initial_below Y a i.1 i.2 hi
  let eX := S.supportedNativeInfinityStableIso a p q hp hq hNX hBX hLX hUX
  let eY := T.supportedNativeInfinityStableIso a p q hp hq hNY hBY hLY hUY
  have heX : G.nativeRightDerivedPostnikovInfinityStableIso X a p q hp hq = eX := by
    apply Iso.ext
    simp only [nativeRightDerivedPostnikovInfinityStableIso,
      nativeRightDerivedPostnikovInfinityPageIso, nativeRightDerivedPostnikovStableWindowIso,
      nativeRightDerivedPostnikovPageWindowIso,
      Abelian.SpectralObject.supportedNativeInfinityStableIso,
      Abelian.SpectralObject.supportedNativePageWindowIso, Iso.trans_hom, Category.assoc]
  have heY : G.nativeRightDerivedPostnikovInfinityStableIso Y a p q hp hq = eY := by
    apply Iso.ext
    simp only [nativeRightDerivedPostnikovInfinityStableIso,
      nativeRightDerivedPostnikovInfinityPageIso, nativeRightDerivedPostnikovStableWindowIso,
      nativeRightDerivedPostnikovPageWindowIso,
      Abelian.SpectralObject.supportedNativeInfinityStableIso,
      Abelian.SpectralObject.supportedNativePageWindowIso, Iso.trans_hom, Category.assoc]
  rw [heX, heY]
  exact Abelian.SpectralObject.supportedNativeInfinityStableIso_naturality
    ((nativeRightDerivedPostnikovSpectralObjectFunctor G).map f)
    a p q hp hq hNX hBX hNY hBY hLX hUX hLY hUY

end CategoryTheory.Functor
