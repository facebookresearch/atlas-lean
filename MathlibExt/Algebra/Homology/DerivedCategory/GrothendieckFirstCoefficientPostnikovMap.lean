/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckPostnikov
public import MathlibExt.Algebra.Homology.SpectralObject.NativeSpectralSequenceMap

/-!
# The original Grothendieck Postnikov map in the first functor

For \(\alpha:F\to F'\), the actual input map is
\(R^+\alpha_{X[0]}\). The fixed second functor's original spectral-object
functor sends this map to a morphism of the same native Postnikov
sequences, with their signed differentials retained.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  {F F' F'' : C ⥤ D} [F.Additive] [F'.Additive] [F''.Additive]
  (G : D ⥤ A) [G.Additive]

/-- **Original first-functor derived-input map.** Let \(C,D\) be abelian categories with derived
categories and enough injectives in \(C\). Let \(F,F':C\to D\) be additive, \(\alpha:F\to F'\),
and \(X\in C\). Put \(Y_F(X)=R^+F(X[0])\) and define \(Y_{F'}(X)\) similarly.

Here \(X[0]\) is the original single complex in degree zero. The transformation acts through its
native right-derived component.

\(f_{\alpha,X}:Y_F(X)\to Y_{F'}(X),\qquad f_{\alpha,X}=(R^+\alpha)_{X[0]}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
abbrev nativeGrothendieckPostnikovFirstCoefficientInputMap (α : F ⟶ F') (X : C) :
    (nativeGrothendieckPostnikovInputFunctor F).obj X ⟶
      (nativeGrothendieckPostnikovInputFunctor F').obj X :=
  α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)

/-- **Original first-functor spectral-object map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Let \(P_G(Y)\) be the original Postnikov spectral object obtained from the canonical truncations
of \(Y\in D^+(D)\) and \(R^+G\). Let \(E_{F,G}(X)\) be its native integer cohomological sequence
on \(Y_F\), starting at page two.

\(\Phi_{\alpha,X}:P_G(Y_F)\to P_G(Y_{F'}),\qquad\Phi_{\alpha,X}=P_G(f_\alpha).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeGrothendieckPostnikovFirstCoefficientMap (α : F ⟶ F') (X : C) :
    nativeRightDerivedPostnikovSpectralObject G
        ((nativeGrothendieckPostnikovInputFunctor F).obj X) ⟶
      nativeRightDerivedPostnikovSpectralObject G
        ((nativeGrothendieckPostnikovInputFunctor F').obj X) :=
  (nativeRightDerivedPostnikovSpectralObjectFunctor G).map
    (nativeGrothendieckPostnikovFirstCoefficientInputMap α X)

/-- **Original first-functor spectral-sequence map.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Let \(P_G(Y)\) be the original Postnikov spectral object obtained from the canonical truncations
of \(Y\in D^+(D)\) and \(R^+G\). Let \(E_{F,G}(X)\) be its native integer cohomological sequence
on \(Y_F\), starting at page two. Denote by \(\varphi_\alpha\) the native page-and-successor map
induced by \(\Phi_\alpha=P_G(f_\alpha)\).

\(\varphi_\alpha:E_{F,G}(X)\to E_{F',G}(X).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
def nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap (α : F ⟶ F') (X : C) :
    nativeGrothendieckPostnikovSpectralSequence F G X ⟶
      nativeGrothendieckPostnikovSpectralSequence F' G X :=
  (nativeGrothendieckPostnikovFirstCoefficientMap G α X).nativeSpectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological

/-- **Original fixed-page first-functor map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Let \(P_G(Y)\) be the original Postnikov spectral object obtained from the canonical truncations
of \(Y\in D^+(D)\) and \(R^+G\). Let \(E_{F,G}(X)\) be its native integer cohomological sequence
on \(Y_F\), starting at page two. For \(r\ge2\), let \(P_{G,r}\) be the original native page
functor and \(\varphi_\alpha\) the sequence map of \(P_G(f_\alpha)\).

\((\varphi_\alpha)_r=P_{G,r}(f_\alpha):E_r(F,G,X)\to E_r(F',G,X).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[simp]
theorem nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap_hom
    (α : F ⟶ F') (X : C) (r : ℤ) (hr : 2 ≤ r) :
    (nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom r hr =
      (nativeRightDerivedPostnikovPageFunctor G r hr).map
        (nativeGrothendieckPostnikovFirstCoefficientInputMap α X) := rfl

/-- **Identity first-functor sequence map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F:C\to D\), \(G:D\to A\) be additive and
\(X\in C\).

Let \(P_G(Y)\) be the original Postnikov spectral object obtained from the canonical truncations
of \(Y\in D^+(D)\) and \(R^+G\). Put \(Y_F=R^+F(X[0])\), and let \(E_{F,G}(X)=E(P_G(Y_F))\) be
its native integer cohomological sequence starting at page two. The identity-coefficient
sequence map \(\varphi_{\operatorname{id}_F}\) is constructed from
\((R^+\operatorname{id}_F)_{X[0]}:Y_F\to Y_F\).

\(\varphi_{\operatorname{id}_F}=\operatorname{id}_{E_{F,G}(X)}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[simp]
theorem nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap_id
    (F : C ⥤ D) [F.Additive] (X : C) :
    nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G (𝟙 F) X = 𝟙 _ := by
  simp only [nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap,
    nativeGrothendieckPostnikovFirstCoefficientMap,
    nativeGrothendieckPostnikovFirstCoefficientInputMap, NatTrans.rightDerivedFunctorPlus_id,
    NatTrans.id_app, Functor.map_id, Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_id]

/-- **Composition of first-functor sequence maps.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Let \(F'':C\to D\) be additive and \(\beta:F'\to
F''\).

Let \(P_G(Y)\) be the original Postnikov spectral object obtained from the canonical truncations
of \(Y\in D^+(D)\) and \(R^+G\). Let \(E_{F,G}(X)\) be its native integer cohomological sequence
on \(Y_F\), starting at page two. Construct each \(\varphi\) from the corresponding native
derived-input map.

\(\varphi_{\alpha\gg\beta}=\varphi_\alpha\gg\varphi_\beta.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[simp]
theorem nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap_comp
    (α : F ⟶ F') (β : F' ⟶ F'') (X : C) :
    nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G (α ≫ β) X =
      nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X ≫
        nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G β X := by
  simp only [nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap,
    nativeGrothendieckPostnikovFirstCoefficientMap,
    nativeGrothendieckPostnikovFirstCoefficientInputMap, NatTrans.rightDerivedFunctorPlus_comp,
    NatTrans.comp_app, Functor.map_comp, Abelian.SpectralObject.Hom.nativeSpectralSequenceMap_comp]

end CategoryTheory.Functor
