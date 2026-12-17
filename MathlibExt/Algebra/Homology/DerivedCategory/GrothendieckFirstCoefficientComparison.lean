/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckFirstCoefficientModels

/-!
# The ordinary Grothendieck comparison in the first functor

The same resolution, coefficient composition, second unit and target
comparisons identify the map induced by \(\alpha:F\to F'\). The
ordinary composite coefficient is \(R^n(\alpha G)\), and the iterated
coefficient is the actual \(H^n(R^+G(R^+\alpha_{X[0]}))\).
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

/-- **First-functor ordinary-composition comparison square.** Let \(C,D,A\) be abelian categories
with derived categories and enough injectives in \(C,D\). Let \(F,F':C\to D\) and \(G:D\to A\)
be additive, \(\alpha:F\to F'\), and \(X\in C\). Write \(Y_F=R^+F(X[0])\) and
\(f_\alpha=(R^+\alpha)_{X[0]}:Y_F\to Y_{F'}\). Here \(GF=G\circ F\), and \(\alpha G:GF\to GF'\)
is postcomposition, with component \(G(\alpha_Z)\) at \(Z\in C\).

For \(n\in\mathbb N\), let \(\theta_F^n:R^n(GF)(X)\to H^n(R^+G(Y_F))\) be the computed
comparison through the same resolution, coefficient composition, native second unit and target
model.

\(R^n(\alpha G)_X\gg\theta_{F'}^n=\theta_F^n\gg H^n(R^+G(f_\alpha)).\)

Diagram-order composition \(u\gg v\) means \(v\circ u\): first apply \(u\), then \(v\).

Source: derived here. -/
@[reassoc]
theorem nativeGrothendieckOrdinaryCompositionComparison_first_coefficient_naturality
    (α : F ⟶ F') (X : C) (n : ℕ) :
    ((whiskerRight α G).rightDerived n).app X ≫
        nativeGrothendieckOrdinaryCompositionComparison F' G X n =
      nativeGrothendieckOrdinaryCompositionComparison F G X n ≫
        (DerivedCategory.Plus.homologyFunctor A (n : ℤ)).map
          (G.rightDerivedFunctorPlus.map
            (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))) := by
  let H := DerivedCategory.Plus.homologyFunctor A (n : ℤ)
  let I := RightDerivedFunctorPlusSingle.resPlus.obj X
  let oF := nativeGrothendieckOrdinaryCompositionModelIso F G X n
  let oF' := nativeGrothendieckOrdinaryCompositionModelIso F' G X n
  let cF := H.map
    (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F G X).hom)
  let cF' := H.map
    (DerivedCategory.Plus.Qh.map (nativeGrothendieckCoefficientModelCompIso F' G X).hom)
  let uF := nativeGrothendieckSecondUnitModelMap F G X (n : ℤ)
  let uF' := nativeGrothendieckSecondUnitModelMap F' G X (n : ℤ)
  let tF := nativeGrothendieckIteratedTargetModelIso F G X (n : ℤ)
  let tF' := nativeGrothendieckIteratedTargetModelIso F' G X (n : ℤ)
  let a₀ := ((whiskerRight α G).rightDerived n).app X
  let a₁ := H.map (DerivedCategory.Plus.Qh.map ((whiskerRight α G).mapHomotopyCategoryPlus.app I))
  let a₂ := H.map (DerivedCategory.Plus.Qh.map
    (G.mapHomotopyCategoryPlus.map (α.mapHomotopyCategoryPlus.app I)))
  let a₃ := H.map (G.rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Qh.map (α.mapHomotopyCategoryPlus.app I)))
  let a₄ := H.map (G.rightDerivedFunctorPlus.map
    (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)))
  have h₀ : a₀ ≫ oF'.hom = oF.hom ≫ a₁ :=
    nativeGrothendieckOrdinaryCompositionModelIso_first_coefficient_naturality G α X n
  have h₁ : a₁ ≫ cF' = cF ≫ a₂ :=
    nativeGrothendieckCoefficientModelCompIso_first_coefficient_naturality G α X (n : ℤ)
  have h₂ : a₂ ≫ uF' = uF ≫ a₃ :=
    nativeGrothendieckSecondUnitModelMap_first_coefficient_naturality G α X (n : ℤ)
  have h₃ : a₄ ≫ tF'.hom = tF.hom ≫ a₃ :=
    nativeGrothendieckIteratedTargetModelIso_first_coefficient_naturality G α X (n : ℤ)
  have hi : a₃ ≫ tF'.inv = tF.inv ≫ a₄ := by
    have ht := congrArg (fun f => tF.inv ≫ f ≫ tF'.inv) h₃
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using ht.symm
  change a₀ ≫ (oF'.hom ≫ cF' ≫ uF' ≫ tF'.inv) =
    (oF.hom ≫ cF ≫ uF ≫ tF.inv) ≫ a₄
  calc
    _ = (a₀ ≫ oF'.hom) ≫ cF' ≫ uF' ≫ tF'.inv := by simp only [Category.assoc]
    _ = (oF.hom ≫ a₁) ≫ cF' ≫ uF' ≫ tF'.inv := by rw [h₀]
    _ = oF.hom ≫ (a₁ ≫ cF') ≫ uF' ≫ tF'.inv := by simp only [Category.assoc]
    _ = oF.hom ≫ (cF ≫ a₂) ≫ uF' ≫ tF'.inv := by rw [h₁]
    _ = oF.hom ≫ cF ≫ (a₂ ≫ uF') ≫ tF'.inv := by simp only [Category.assoc]
    _ = oF.hom ≫ cF ≫ (uF ≫ a₃) ≫ tF'.inv := by rw [h₂]
    _ = oF.hom ≫ cF ≫ uF ≫ (a₃ ≫ tF'.inv) := by simp only [Category.assoc]
    _ = oF.hom ≫ cF ≫ uF ≫ (tF.inv ≫ a₄) := by rw [hi]
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.Functor
