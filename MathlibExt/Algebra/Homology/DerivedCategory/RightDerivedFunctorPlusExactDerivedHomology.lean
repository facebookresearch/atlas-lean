/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.PlusHomologyFunctorFactors

/-!
# Exact-functor homology comparisons on all bounded-below derived objects

The original exact-unit homology chart descends through the fully faithful
native localization precomposition. Its components retain the original chart
and give naturality for every actual derived morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- **Exact homology chart on localization images.**

For additive homology-preserving \(F:C\to D\), with enough injectives in \(C\)
and fixed derived categories, the original chart and native factorization give
\(H_D^n(R^+F(Q_CA))\simeq F(H_C^n(Q_CA))\), naturally in original complexes \(A\).

Source: derived here.
-/
def rightDerivedFunctorPlusExactHomologySourceIso (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  rightDerivedFunctorPlusExactHomologyNatIso F n ≪≫
    (Functor.isoWhiskerRight (DerivedCategory.Plus.homologyFunctorFactors C n) F).symm

/-- **Exact derived homology on every bounded-below object.**

For additive homology-preserving \(F:C\to D\), with enough injectives in \(C\)
and fixed derived categories, native localization gives
\(H_D^n\circ R^+F\simeq F\circ H_C^n\) on all of \(D^+(C)\).

Source: derived here.
-/
def rightDerivedFunctorPlusExactDerivedHomologyNatIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
    (CochainComplex.Plus.quasiIso C) D).preimageIso
      (rightDerivedFunctorPlusExactHomologySourceIso F n)

/-- **Forward derived homology component on an original complex.**

With \(\rho_F^n\) the global comparison and \(s_F^n\) its original source chart,
\(\rho_F^n(Q_CA)=s_F^n(A)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_app_Q
    (n : ℤ) (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app
        (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactHomologySourceIso F n).hom.app A := by
  have h := (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
    (CochainComplex.Plus.quasiIso C) D).map_preimage
      (rightDerivedFunctorPlusExactHomologySourceIso F n).hom
  exact congr_app h A

/-- **Inverse derived homology component on an original complex.**

The inverse global chart has the original inverse component:
\(\rho_F^n(Q_CA)^{-1}=s_F^n(A)^{-1}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_inv_app_Q
    (n : ℤ) (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app
        (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactHomologySourceIso F n).inv.app A := by
  have h := (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
    (CochainComplex.Plus.quasiIso C) D).map_preimage
      (rightDerivedFunctorPlusExactHomologySourceIso F n).inv
  exact congr_app h A

/-- **Global homology retains the original exact-unit reader.**

Let \(\epsilon_n(A):H_C^n(Q_CA)\simeq H_{\mathrm{orig}}^n(A)\).
Then \(F(\epsilon_n(A))\circ\rho_F^n(Q_CA)\) is the original exact-unit homology
comparison \(H_D^n(R^+F(Q_CA))\simeq F(H_{\mathrm{orig}}^n(A))\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_app_Q_original
    (n : ℤ) (A : CochainComplex.Plus C) :
    (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app
        (DerivedCategory.Plus.Q.obj A) ≫
        F.map ((DerivedCategory.Plus.homologyFunctorFactors C n).hom.app A) =
      (rightDerivedFunctorPlusExactHomologyIso F A n).hom := by
  rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_app_Q]
  simp [rightDerivedFunctorPlusExactHomologySourceIso, Category.assoc,
    rightDerivedFunctorPlusExactHomologyNatIso_hom_app]

/-- **Global inverse homology retains the original inverse reader.**

The native factorization satisfies
\(\rho_F^n(Q_CA)^{-1}\circ F(\epsilon_n(A)^{-1})\)
equal to the inverse original exact-unit homology comparison.

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_inv_app_Q_original
    (n : ℤ) (A : CochainComplex.Plus C) :
    F.map ((DerivedCategory.Plus.homologyFunctorFactors C n).inv.app A) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app
          (DerivedCategory.Plus.Q.obj A) =
      (rightDerivedFunctorPlusExactHomologyIso F A n).inv := by
  rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_inv_app_Q]
  simp [rightDerivedFunctorPlusExactHomologySourceIso, Category.assoc,
    rightDerivedFunctorPlusExactHomologyNatIso_inv_app]

/-- **Exact homology naturality for an actual derived morphism.**

For additive homology-preserving \(F:C\to D\), with enough injectives in \(C\)
and fixed derived categories, every \(f:X\to Y\) in \(D^+(C)\) satisfies
\(\rho_F^n(Y)\circ H_D^n(R^+F(f))=F(H_C^n(f))\circ\rho_F^n(X)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_naturality
    (n : ℤ) {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map f) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app Y =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app X ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) :=
  (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.naturality f

/-- **Inverse exact homology naturality for an actual derived morphism.**

Under the same exact-functor hypotheses,
\(\rho_F^n(Y)^{-1}\circ F(H_C^n(f))
 =H_D^n(R^+F(f))\circ\rho_F^n(X)^{-1}\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_inv_naturality
    (n : ℤ) {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app Y =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app X ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map f) :=
  (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.naturality f

end CategoryTheory.Functor
