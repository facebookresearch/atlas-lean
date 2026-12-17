/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientComparison

/-!
# The ordinary composite isomorphism in the first coefficient functor

When both first coefficient functors send source injectives to
\(G\)-acyclic objects, their existing ordinary Grothendieck comparison
maps are invertible. The actual first-functor coefficient square
therefore transports through these computed inverses.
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
  [PreservesFiniteLimits G]

/-- **First-functor inverse ordinary-comparison square.** Let \(C,D,A\) be abelian categories with
derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\) be
additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Assume \(G\) preserves finite limits. For every
injective \(J\in C\) and \(s\in\mathbb N\), assume both \(R^{s+1}G(FJ)=0\) and
\(R^{s+1}G(F'J)=0\). Here \(GF=G\circ F\), and \(\alpha G:GF\to GF'\) is postcomposition, with
component \(G(\alpha_Z)\) at \(Z\in C\).

For \(n\in\mathbb N\), the same computed comparison is the isomorphism
\(\Theta_F^n:R^n(GF)(X)\cong H^n(R^+G(Y_F))\); define \(\Theta_{F'}^n\) with the second
acyclicity hypothesis.

\((\Theta_F^n)^{-1}\gg R^n(\alpha G)_X=H^n(R^+G(f_\alpha))\gg(\Theta_{F'}^n)^{-1}.\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionIso_inv_first_coefficient_naturality
    (hF : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))
    (hF' : ∀ (J : C) [Injective J] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F'.obj J)))
    (α : F ⟶ F') (X : C) (n : ℕ) :
    (nativeGrothendieckOrdinaryCompositionIso F G hF X n).inv ≫
        ((whiskerRight α G).rightDerived n).app X =
      (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (G.rightDerivedFunctorPlus.map
            (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))) ≫
        (nativeGrothendieckOrdinaryCompositionIso F' G hF' X n).inv := by
  apply (cancel_mono (nativeGrothendieckOrdinaryCompositionIso F' G hF' X n).hom).mp
  simp only [Category.assoc]
  have h := nativeGrothendieckOrdinaryCompositionComparison_first_coefficient_naturality
    G α X n
  change (nativeGrothendieckOrdinaryCompositionIso F G hF X n).inv ≫
      ((whiskerRight α G).rightDerived n).app X ≫
      nativeGrothendieckOrdinaryCompositionComparison F' G X n = _
  rw [h]
  change (nativeGrothendieckOrdinaryCompositionIso F G hF X n).inv ≫
      (nativeGrothendieckOrdinaryCompositionIso F G hF X n).hom ≫ _ = _
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Functor
