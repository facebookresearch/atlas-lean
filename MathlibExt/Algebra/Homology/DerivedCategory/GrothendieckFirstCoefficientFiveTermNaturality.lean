/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientE2Naturality
public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovInputFiveTermNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeGrothendieckFiveTerm

/-!
# First-functor coefficient squares of the original Grothendieck row

The actual derived input map of \(F\to F'\), the original Postnikov
edges, and the ordinary second-page readers give the first-functor
squares of the Grothendieck five-term maps. The middle coefficient is
the original \(H^n(R^+G(R^+\alpha_{X[0]}))\).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A]
  [HasWidePullbacks.{vA} A] [HasCoproducts.{vA} A]
  {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ A) [G.Additive]

/-- **Original iterated-target first-functor map.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

For \(n\in\mathbb Z\), this is the ordinary cohomology map of the original derived input
morphism after \(R^+G\).

\(c_\alpha^n:H^n(R^+G(Y_F))\to H^n(R^+G(Y_{F'})),\qquad c_\alpha^n=H^n(R^+G(f_\alpha)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
abbrev nativeGrothendieckFiveTermFirstCoefficientTargetMap
    (α : F ⟶ F') (X : C) (n : ℤ) :
    nativeGrothendieckFiveTermTarget F G X n ⟶ nativeGrothendieckFiveTermTarget F' G X n :=
  (DerivedCategory.Plus.homologyFunctor A n).map
    (G.rightDerivedFunctorPlus.map (nativeGrothendieckPostnikovFirstCoefficientInputMap α X))

/-- **Original leading five-term first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined.

Use the original maps \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\), \(a_F:H^1(R^+G(Y_F))\to
R^0G(R^1F(X))\), \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\), and signed \(d_F:R^0G(R^1F(X))\to
R^2G(R^0F(X))\). Set \(c_\alpha^n=H^n(R^+G(f_\alpha))\). The inputs \(Y_F,Y_{F'}\) are
connective by native derivation of their degree-zero single complexes.

\(R^1G(R^0\alpha_X)\gg l_{F'}=l_F\gg c_\alpha^1.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermFirst_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    (G.rightDerived 1).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckFiveTermFirst F' G X =
      nativeGrothendieckFiveTermFirst F G X ≫
        nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1 := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let Y' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let f := nativeGrothendieckPostnikovFirstCoefficientInputMap α X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  letI : Y'.IsGE 0 := F'.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_first_coefficient_naturality G α X 1 0
  have h₁ := nativePostnikovFiveTermFirstMap_input_naturality G f
  unfold nativeGrothendieckFiveTermFirst
  calc
    _ = ((G.rightDerived 1).map ((α.rightDerived 0).app X) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 1 0).inv) ≫
        G.nativePostnikovFiveTermFirstMap Y' := by simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 1 0).inv ≫
        ((nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom
          2 (by decide)).f (1, 0)) ≫ G.nativePostnikovFiveTermFirstMap Y' := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-one five-term first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined.

Use the original maps \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\), \(a_F:H^1(R^+G(Y_F))\to
R^0G(R^1F(X))\), \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\), and signed \(d_F:R^0G(R^1F(X))\to
R^2G(R^0F(X))\). Set \(c_\alpha^n=H^n(R^+G(f_\alpha))\). The native connective inputs earn the
first-quadrant support used by the infinity quotient edges.

\(c_\alpha^1\gg a_{F'}=a_F\gg R^0G(R^1\alpha_X).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermDegreeOne_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1 ≫
        nativeGrothendieckFiveTermDegreeOne F' G X =
      nativeGrothendieckFiveTermDegreeOne F G X ≫
        (G.rightDerived 0).map ((α.rightDerived 1).app X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let Y' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let f := nativeGrothendieckPostnikovFirstCoefficientInputMap α X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  letI : Y'.IsGE 0 := F'.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativePostnikovFiveTermDegreeOneMap_input_naturality G f
  have h₁ := nativeGrothendieckPostnikovE2Iso_first_coefficient_naturality G α X 0 1
  unfold nativeGrothendieckFiveTermDegreeOne
  calc
    _ = (nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 1 ≫
        G.nativePostnikovFiveTermDegreeOneMap Y') ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 0 1).hom := by simp only [Category.assoc]
    _ = (G.nativePostnikovFiveTermDegreeOneMap Y ≫
        ((nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom
          2 (by decide)).f (0, 1)) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 0 1).hom := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original degree-two five-term first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(A\) is locally small and well-powered
and has wide pullbacks and coproducts at its hom universe, so the genuine native infinity pages
are defined.

Use the original maps \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\), \(a_F:H^1(R^+G(Y_F))\to
R^0G(R^1F(X))\), \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\), and signed \(d_F:R^0G(R^1F(X))\to
R^2G(R^0F(X))\). Set \(c_\alpha^n=H^n(R^+G(f_\alpha))\). The degree-two map retains the original
infinity cokernel projection and first-row image inclusion.

\(R^2G(R^0\alpha_X)\gg b_{F'}=b_F\gg c_\alpha^2.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermDegreeTwo_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    (G.rightDerived 2).map ((α.rightDerived 0).app X) ≫
        nativeGrothendieckFiveTermDegreeTwo F' G X =
      nativeGrothendieckFiveTermDegreeTwo F G X ≫
        nativeGrothendieckFiveTermFirstCoefficientTargetMap G α X 2 := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let Y' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let f := nativeGrothendieckPostnikovFirstCoefficientInputMap α X
  letI : Y.IsGE 0 := F.nativeGrothendieckPostnikovInput_isGE X
  letI : Y'.IsGE 0 := F'.nativeGrothendieckPostnikovInput_isGE X
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_first_coefficient_naturality G α X 2 0
  have h₁ := nativePostnikovFiveTermDegreeTwoMap_input_naturality G f
  unfold nativeGrothendieckFiveTermDegreeTwo
  calc
    _ = ((G.rightDerived 2).map ((α.rightDerived 0).app X) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 2 0).inv) ≫
        G.nativePostnikovFiveTermDegreeTwoMap Y' := by simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 2 0).inv ≫
        ((nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X).hom
          2 (by decide)).f (2, 0)) ≫ G.nativePostnikovFiveTermDegreeTwoMap Y' := by rw [h₀]
    _ = _ := by rw [Category.assoc, h₁]; simp only [Category.assoc]

/-- **Original signed transgression first-functor square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Use the original maps \(l_F:R^1G(R^0F(X))\to H^1(R^+G(Y_F))\), \(a_F:H^1(R^+G(Y_F))\to
R^0G(R^1F(X))\), \(b_F:R^2G(R^0F(X))\to H^2(R^+G(Y_F))\), and signed \(d_F:R^0G(R^1F(X))\to
R^2G(R^0F(X))\). Set \(c_\alpha^n=H^n(R^+G(f_\alpha))\). The transgression \(d_F\) is the same
signed native second-page differential transported by the ordinary second-page readers.

\(R^0G(R^1\alpha_X)\gg d_{F'}=d_F\gg R^2G(R^0\alpha_X).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckFiveTermTransgression_first_coefficient_naturality
    (α : F ⟶ F') (X : C) :
    (G.rightDerived 0).map ((α.rightDerived 1).app X) ≫
        nativeGrothendieckFiveTermTransgression F' G X =
      nativeGrothendieckFiveTermTransgression F G X ≫
        (G.rightDerived 2).map ((α.rightDerived 0).app X) := by
  let Y := (nativeGrothendieckPostnikovInputFunctor F).obj X
  let Y' := (nativeGrothendieckPostnikovInputFunctor F').obj X
  let φ := nativeGrothendieckPostnikovFirstCoefficientSpectralSequenceMap G α X
  have h₀ := nativeGrothendieckPostnikovE2Iso_inv_first_coefficient_naturality G α X 0 1
  have h₁ := φ.nativeFiveTermTransgression_naturality
  have h₂ := nativeGrothendieckPostnikovE2Iso_first_coefficient_naturality G α X 2 0
  unfold nativeGrothendieckFiveTermTransgression
  calc
    _ = ((G.rightDerived 0).map ((α.rightDerived 1).app X) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 0 1).inv) ≫
        G.nativePostnikovTransgression Y' ≫ (nativeGrothendieckPostnikovE2Iso F' G X 2 0).hom := by
      simp only [Category.assoc]
    _ = ((nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        (φ.hom 2 (by decide)).f (0, 1)) ≫ G.nativePostnikovTransgression Y' ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 2 0).hom := by rw [h₀]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        ((φ.hom 2 (by decide)).f (0, 1) ≫ G.nativePostnikovTransgression Y') ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 2 0).hom := by simp only [Category.assoc]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫
        (G.nativePostnikovTransgression Y ≫ (φ.hom 2 (by decide)).f (2, 0)) ≫
        (nativeGrothendieckPostnikovE2Iso F' G X 2 0).hom := by rw [h₁]
    _ = (nativeGrothendieckPostnikovE2Iso F G X 0 1).inv ≫ G.nativePostnikovTransgression Y ≫
        ((φ.hom 2 (by decide)).f (2, 0) ≫
          (nativeGrothendieckPostnikovE2Iso F' G X 2 0).hom) := by simp only [Category.assoc]
    _ = _ := by rw [h₂]; simp only [Category.assoc]

end CategoryTheory.Functor
