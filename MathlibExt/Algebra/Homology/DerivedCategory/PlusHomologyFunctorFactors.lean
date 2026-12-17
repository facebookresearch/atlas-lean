/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactHomology

/-!
# Original homology factorization for bounded-below derived localization

The native full-subcategory inclusion and derived homology factorization identify
bounded-below derived homology of an original complex with its ordinary homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC wC

namespace DerivedCategory.Plus

variable (C : Type uC) [Category.{vC} C] [Abelian C]
    [HasDerivedCategory.{wC} C]

/-- **Original bounded-below homology factorization.**

For abelian \(C\) with its fixed derived category,
\(H_C^n\circ Q_C\simeq H_{\mathrm{orig}}^n\):
\(H_C^n(Q_CA)\simeq H_{\mathrm{orig}}^n(A)\) for every original bounded-below complex.

Source: derived here.
-/
def homologyFunctorFactors (n : ℤ) :
    Q ⋙ homologyFunctor C n ≅ CochainComplex.Plus.originalHomologyFunctor C n :=
  (Functor.associator Q (ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
      (DerivedCategory.homologyFunctor C n)).symm ≪≫
    Functor.isoWhiskerRight (QCompιIso C) (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.associator (CochainComplex.Plus.ι C) DerivedCategory.Q
      (DerivedCategory.homologyFunctor C n) ≪≫
    Functor.isoWhiskerLeft (CochainComplex.Plus.ι C)
      (DerivedCategory.homologyFunctorFactors C n)

/-- **Original map in bounded-below homology coordinates.**

For an original \(f:A\to B\), the comparison \(\epsilon_n\) satisfies
\(\epsilon_n(B)\circ H_C^n(Q_Cf)=H_{\mathrm{orig}}^n(f)\circ\epsilon_n(A)\).

Source: derived here.
-/
@[reassoc]
theorem homologyFunctorFactors_hom_naturality
    (n : ℤ) {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    (homologyFunctor C n).map (Q.map f) ≫
        (homologyFunctorFactors C n).hom.app B =
      (homologyFunctorFactors C n).hom.app A ≫ homologyMap f.hom n :=
  (homologyFunctorFactors C n).hom.naturality f

/-- **Inverse original homology coordinates.**

The same original \(f:A\to B\) satisfies
\(\epsilon_n(B)^{-1}\circ H_{\mathrm{orig}}^n(f)
 =H_C^n(Q_Cf)\circ\epsilon_n(A)^{-1}\).

Source: derived here.
-/
@[reassoc]
theorem homologyFunctorFactors_inv_naturality
    (n : ℤ) {A B : CochainComplex.Plus C} (f : A ⟶ B) :
    homologyMap f.hom n ≫ (homologyFunctorFactors C n).inv.app B =
      (homologyFunctorFactors C n).inv.app A ≫
        (homologyFunctor C n).map (Q.map f) :=
  (homologyFunctorFactors C n).inv.naturality f

end DerivedCategory.Plus
