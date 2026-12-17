/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.FirstCoefficientCompositionNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.SingletonResolutionCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionCoefficientReaders
public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryCompositionIso

/-!
# The same Grothendieck models under a first-functor transformation

For \(\alpha:F\to F'\), the first coefficient complexes use the same
injective resolution of \(X\). The ordinary, composition, second-unit
and iterated-target maps retain the resulting map \(F(I_X)\to F'(I_X)\).
All comparisons here are the previously constructed models.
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
  {F F' : C ⥤ D} [F.Additive] [F'.Additive] (G : D ⥤ A) [G.Additive]

/-- **First-functor ordinary resolution-model square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Here \(GF=G\circ F\), and \(\alpha G:GF\to GF'\)
is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(I_X\) be the bounded-below injective-resolution object used by the native resolution
functor, and \(Q_h\) the localization from bounded-below homotopy objects. Put \(K_F=F(I_X)\)
and \(\alpha_I:K_F\to K_{F'}\) for the original mapped coefficient. For \(n\in\mathbb N\), let
\(\mathcal O_F^n:R^n(GF)(X)\cong H^n(Q_h((GF)(I_X)))\) be the computed ordinary model
comparison. Here \((\alpha G)_I\) is the first coefficient transformation followed by \(G\) on
the same resolution.

\(R^n(\alpha G)_X\gg\mathcal O_{F'}^n=\mathcal O_F^n\gg H^n(Q_h((\alpha G)_I)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionModelIso_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (n : ℕ) :
    ((whiskerRight α G).rightDerived n).app X ≫
        (nativeGrothendieckOrdinaryCompositionModelIso F' G X n).hom =
      (nativeGrothendieckOrdinaryCompositionModelIso F G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (DerivedCategory.Plus.Qh.map
            ((whiskerRight α G).mapHomotopyCategoryPlus.app
              (RightDerivedFunctorPlusSingle.resPlus.obj X))) := by
  let β := whiskerRight α G
  let H := DerivedCategory.Plus.homologyFunctor A (n : ℤ)
  have h₀ := rightDerivedFunctorPlusSingleComparison_coefficient_naturality β n X
  have h₁ := congrArg (fun f => H.map f)
    (nativeFirstDerivedSingleResolutionIso_coefficient_naturality β X)
  change (β.rightDerived n).app X ≫
      ((RightDerivedFunctorPlusSingle.rightDerivedIso (F' ⋙ G) n).hom.app X ≫
        H.map ((F' ⋙ G).nativeFirstDerivedSingleResolutionIso.hom.app X)) =
    ((RightDerivedFunctorPlusSingle.rightDerivedIso (F ⋙ G) n).hom.app X ≫
      H.map ((F ⋙ G).nativeFirstDerivedSingleResolutionIso.hom.app X)) ≫ _
  calc
    _ = ((β.rightDerived n).app X ≫
        (RightDerivedFunctorPlusSingle.rightDerivedIso (F' ⋙ G) n).hom.app X) ≫
        H.map ((F' ⋙ G).nativeFirstDerivedSingleResolutionIso.hom.app X) := by
      simp only [Category.assoc]
    _ = ((RightDerivedFunctorPlusSingle.rightDerivedIso (F ⋙ G) n).hom.app X ≫
        H.map (β.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫
        H.map ((F' ⋙ G).nativeFirstDerivedSingleResolutionIso.hom.app X) := by rw [h₀]
    _ = (RightDerivedFunctorPlusSingle.rightDerivedIso (F ⋙ G) n).hom.app X ≫
        (H.map (β.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≫
          H.map ((F' ⋙ G).nativeFirstDerivedSingleResolutionIso.hom.app X)) := by
      simp only [Category.assoc]
    _ = _ := by
      rw [← H.map_comp, h₁]
      simp only [H.map_comp, Category.assoc]

/-- **First-functor coefficient-composition model square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Here \(GF=G\circ F\), and \(\alpha G:GF\to GF'\)
is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

Let \(I_X\) be the bounded-below injective-resolution object used by the native resolution
functor, and \(Q_h\) the localization from bounded-below homotopy objects. Put \(K_F=F(I_X)\)
and \(\alpha_I:K_F\to K_{F'}\) for the original mapped coefficient. For \(n\in\mathbb Z\), let
\(\mathcal C_F^n:H^n(Q_h((GF)(I_X)))\cong H^n(Q_h(GK_F))\) be the native composition comparison,
with its original hom used in the equation.

\(H^n(Q_h((\alpha G)_I))\gg\mathcal C_{F'}^n=\mathcal C_F^n\gg H^n(Q_h(G\alpha_I)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckCoefficientModelCompIso_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (DerivedCategory.Plus.Qh.map
          ((whiskerRight α G).mapHomotopyCategoryPlus.app
            (RightDerivedFunctorPlusSingle.resPlus.obj X))) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F' G X).hom) =
      (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom) ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (DerivedCategory.Plus.Qh.map
            (G.mapHomotopyCategoryPlus.map
              (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)))) := by
  have h := mapHomotopyCategoryPlusCompIso_inv_first_coefficient_naturality G α
    (RightDerivedFunctorPlusSingle.resPlus.obj X)
  simpa only [Functor.map_comp] using
    congrArg (fun f => (DerivedCategory.Plus.homologyFunctor A n).map
      (DerivedCategory.Plus.Qh.map f)) h

/-- **First-functor second-unit model square.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Let \(I_X\) be the bounded-below injective-resolution object used by the native resolution
functor, and \(Q_h\) the localization from bounded-below homotopy objects. Put \(K_F=F(I_X)\)
and \(\alpha_I:K_F\to K_{F'}\) for the original mapped coefficient. For \(n\in\mathbb Z\), let
\(u_F^n:H^n(Q_h(GK_F))\to H^n(R^+G(Q_hK_F))\) be the original native second-unit map on this
model.

\(H^n(Q_h(G\alpha_I))\gg u_{F'}^n=u_F^n\gg H^n(R^+G(Q_h\alpha_I)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckSecondUnitModelMap_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (DerivedCategory.Plus.Qh.map
          (G.mapHomotopyCategoryPlus.map
            (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)))) ≫
        nativeGrothendieckSecondUnitModelMap F' G X n =
      nativeGrothendieckSecondUnitModelMap F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (G.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Qh.map
              (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)))) := by
  have h := G.rightDerivedFunctorPlusUnith.naturality
    (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X))
  simpa only [Functor.map_comp] using
    congrArg (fun f => (DerivedCategory.Plus.homologyFunctor A n).map f) h

/-- **First-functor iterated-target model square.** Let \(C,D,A\) be abelian categories with derived
categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be additive,
\(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\).

Let \(I_X\) be the bounded-below injective-resolution object used by the native resolution
functor, and \(Q_h\) the localization from bounded-below homotopy objects. Put \(K_F=F(I_X)\)
and \(\alpha_I:K_F\to K_{F'}\) for the original mapped coefficient. For \(n\in\mathbb Z\), let
\(\mathcal T_F^n:H^n(R^+G(Y_F))\cong H^n(R^+G(Q_hK_F))\) be the comparison obtained by applying
\(R^+G\) to the computed first-resolution model of \(F\).

\(H^n(R^+G(f_\alpha))\gg\mathcal T_{F'}^n=\mathcal T_F^n\gg H^n(R^+G(Q_h\alpha_I)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckIteratedTargetModelIso_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (G.rightDerivedFunctorPlus.map
          (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫
        (nativeGrothendieckIteratedTargetModelIso F' G X n).hom =
      (nativeGrothendieckIteratedTargetModelIso F G X n).hom ≫
        (DerivedCategory.Plus.homologyFunctor A n).map
          (G.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Qh.map
              (α.mapHomotopyCategoryPlus.app (RightDerivedFunctorPlusSingle.resPlus.obj X)))) := by
  have h := nativeFirstDerivedSingleResolutionIso_coefficient_naturality α X
  simpa only [Functor.map_comp] using
    congrArg (fun f => (DerivedCategory.Plus.homologyFunctor A n).map
      (G.rightDerivedFunctorPlus.map f)) h

end CategoryTheory.Functor
