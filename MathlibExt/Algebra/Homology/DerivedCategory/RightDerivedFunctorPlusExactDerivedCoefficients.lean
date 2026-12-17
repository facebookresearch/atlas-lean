/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactDerivedHomology

/-!
# Coefficient maps in global exact derived homology

Native localization extensionality extends the original coefficient square
to every bounded-below derived object. The resulting charts retain actual
coefficient compositions and actual derived morphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]

/-- **Coefficient naturality of the global exact homology chart.**

For additive homology-preserving \(F,G:C\to D\), with enough injectives in \(C\)
and fixed derived categories, every coefficient transformation \(\tau:F\to G\)
satisfies
\(\rho_G^n\circ H_D^n(R^+\tau)=\tau_{H_C^n}\circ\rho_F^n\) on all of \(D^+(C)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient
    (τ : F ⟶ G) (n : ℤ) :
    whiskerRight τ.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D n) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso G n).hom =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom ≫
        whiskerLeft (DerivedCategory.Plus.homologyFunctor C n) τ := by
  apply Localization.natTrans_ext
    (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
    (CochainComplex.Plus.quasiIso C)
  intro A
  dsimp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app]
  let e := (DerivedCategory.Plus.homologyFunctorFactors C n).app A
  rw [← cancel_mono (G.map e.hom)]
  calc
    (DerivedCategory.Plus.homologyFunctor D n).map
          (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A)) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso G n).hom.app
          (DerivedCategory.Plus.Q.obj A) ≫ G.map e.hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj A)) ≫
        (rightDerivedFunctorPlusExactHomologyIso G A n).hom := by
      rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_app_Q_original_assoc]
    _ = (rightDerivedFunctorPlusExactHomologyIso F A n).hom ≫
        τ.app (A.obj.homology n) :=
      rightDerivedFunctorPlusExactHomologyIso_coefficient τ A n
    _ = (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app
          (DerivedCategory.Plus.Q.obj A) ≫ F.map e.hom ≫
        τ.app (A.obj.homology n) := by
      rw [Category.assoc,
        rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_app_Q_original]
    _ = (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app
          (DerivedCategory.Plus.Q.obj A) ≫
        τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj
          (DerivedCategory.Plus.Q.obj A)) ≫ G.map e.hom := by
      rw [τ.naturality e.hom]

/-- **Actual coefficient component of global derived homology.**

For the same exact coefficient functors and \(\tau:F\to G\), every \(X\in D^+(C)\)
satisfies
\(\rho_G^n(X)\circ H_D^n(R^+\tau_X)=\tau_{H_C^nX}\circ\rho_F^n(X)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app
    (τ : F ⟶ G) (n : ℤ) (X : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app X) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso G n).hom.app X =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app X ≫
        τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj X) :=
  congr_app (rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient τ n) X

/-- **Original coefficient component as a global homology conjugate.**

For \(X\in D^+(C)\), the coefficient component is
\(\tau_{H_C^nX}=\rho_G^n(X)\circ H_D^n(R^+\tau_X)\circ\rho_F^n(X)^{-1}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_conjugation
    (τ : F ⟶ G) (n : ℤ) (X : DerivedCategory.Plus C) :
    τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj X) =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app X ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (τ.rightDerivedFunctorPlus.app X) ≫
        (rightDerivedFunctorPlusExactDerivedHomologyNatIso G n).hom.app X := by
  rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app,
    Iso.inv_hom_id_app_assoc]

/-- **Actual derived morphisms with coefficient maps.**

For \(\tau:F\to G\) and \(f:X\to Y\) in \(D^+(C)\),
\[
\rho_G^n(Y)\circ H_D^n(RG(f))\circ H_D^n(R^+\tau_X)
=G(H_C^nf)\circ\tau_{H_C^nX}\circ\rho_F^n(X).
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_mixed_map
    (τ : F ⟶ G) (n : ℤ) {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app X) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (G.rightDerivedFunctorPlus.map f) ≫
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso G n).hom.app Y =
    (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app X ≫
      τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj X) ≫
      G.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_naturality,
    ← Category.assoc,
    rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app,
    Category.assoc]

/-- **Composition of actual global coefficient maps.**

For \(\tau:F\to G\), \(\sigma:G\to H\), and \(X\in D^+(C)\), the global chart
retains \(\sigma_{H_C^nX}\circ\tau_{H_C^nX}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (n : ℤ) (X : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app X) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (σ.rightDerivedFunctorPlus.app X) ≫
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso H n).hom.app X =
    (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app X ≫
      τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj X) ≫
      σ.app ((DerivedCategory.Plus.homologyFunctor C n).obj X) := by
  rw [rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app,
    ← Category.assoc,
    rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app,
    Category.assoc]

end CategoryTheory.Functor
