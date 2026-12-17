/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientPostnikovMap
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionCoefficientReaders

/-!
# The ordinary Grothendieck second page in the first functor

The actual Postnikov input map of \(\alpha:F\to F'\) induces
\(R^pG(R^q\alpha_X)\) on the original second page. The existing
ordinary input-morphism reader and the first-resolution coefficient
reader identify that map without an assumed second-page family.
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
  {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ A) [G.Additive]

/-- **Ordinary second-page first-functor square.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

For \(p,q\in\mathbb N\), let \(\varepsilon_{F,G}^{p,q}:E_2^{p,q}(F,G,X)\cong R^pG(R^qF(X))\) be
the existing ordinary second-page reader. Let \(\varphi_\alpha\) be the native sequence map of
\(P_G(f_\alpha)\).

\((\varphi_\alpha)_2^{p,q}\gg\varepsilon_{F',G}^{p,q}=\varepsilon_{F,G}^{p,q}\gg
R^pG(R^q\alpha_X).\)

Here \(P_G(V)\), for \(V\in D^+(D)\), is the original fixed-\(G\) Postnikov spectral object
formed from the canonical truncation intervals of \(V\) and \(R^+G\). Write
\(E_{F,G}(X)=E(P_G(Y_F))\) for its native integer cohomological sequence, starting at page two,
with \(Y_F=R^+F(X[0])\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (p q : ℕ) :
    ((nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom
        2 (by decide)).f ((p : ℤ), (q : ℤ)) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X p q).hom =
      (nativeGrothendieckPostnikovE2Iso F G X p q).hom ≫
        (G.rightDerived p).map ((α.rightDerived q).app X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let Y' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let f := nativeGrothendieckPostnikovFirstCoefficientInputMap α X
  let eF := (F.rightDerivedFunctorPlusSingleIso q).app X
  let eF' := (F'.rightDerivedFunctorPlusSingleIso q).app X
  have h₀ := G.nativeRightDerivedPostnikovOrdinaryE2Iso_naturality f p (q : ℤ)
  have h₁ := rightDerivedFunctorPlusSingleIso_coefficient_naturality α q X
  change ((nativeRightDerivedPostnikovPageFunctor G 2 (by decide)).map f).f
      ((p : ℤ), (q : ℤ)) ≫
      ((G.nativeRightDerivedPostnikovOrdinaryE2Iso Y' p (q : ℤ)).hom ≫
        (G.rightDerived p).map eF'.hom) =
    ((G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
      (G.rightDerived p).map eF.hom) ≫ (G.rightDerived p).map ((α.rightDerived q).app X)
  calc
    _ = (((nativeRightDerivedPostnikovPageFunctor G 2 (by decide)).map f).f
        ((p : ℤ), (q : ℤ)) ≫ (G.nativeRightDerivedPostnikovOrdinaryE2Iso Y' p (q : ℤ)).hom) ≫
        (G.rightDerived p).map eF'.hom := by simp only [Category.assoc]
    _ = ((G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        (G.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map f)) ≫
        (G.rightDerived p).map eF'.hom := by rw [h₀]
    _ = (G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        (G.rightDerived p).map
          ((DerivedCategory.Plus.homologyFunctor D (q : ℤ)).map f ≫ eF'.hom) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (G.nativeRightDerivedPostnikovOrdinaryE2Iso Y p (q : ℤ)).hom ≫
        (G.rightDerived p).map (eF.hom ≫ (α.rightDerived q).app X) := by rw [h₁]
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

/-- **Inverse ordinary second-page first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

For \(p,q\in\mathbb N\), let \(\varepsilon_{F,G}^{p,q}:E_2^{p,q}(F,G,X)\cong R^pG(R^qF(X))\) be
the existing ordinary second-page reader. Let \(\varphi_\alpha\) be the native sequence map of
\(P_G(f_\alpha)\).

\(R^pG(R^q\alpha_X)\gg(\varepsilon_{F',G}^{p,q})^{-1} =
(\varepsilon_{F,G}^{p,q})^{-1}\gg(\varphi_\alpha)_2^{p,q}.\)

Here \(P_G(V)\), for \(V\in D^+(D)\), is the original fixed-\(G\) Postnikov spectral object
formed from the canonical truncation intervals of \(V\) and \(R^+G\). Write
\(E_{F,G}(X)=E(P_G(Y_F))\) for its native integer cohomological sequence, starting at page two,
with \(Y_F=R^+F(X[0])\).

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckPostnikovE2Iso_inv_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (p q : ℕ) :
    (G.rightDerived p).map ((α.rightDerived q).app X) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X p q).inv =
      (nativeGrothendieckPostnikovE2Iso F G X p q).inv ≫
        ((nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom
          2 (by decide)).f ((p : ℤ), (q : ℤ)) := by
  have h := nativeGrothendieckPostnikovE2Iso_first_coefficient_naturality G α X p q
  have ht := congrArg
    (fun f => (nativeGrothendieckPostnikovE2Iso F G X p q).inv ≫ f ≫
      (nativeGrothendieckPostnikovE2Iso F' G X p q).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using ht.symm

end CategoryTheory.Functor
