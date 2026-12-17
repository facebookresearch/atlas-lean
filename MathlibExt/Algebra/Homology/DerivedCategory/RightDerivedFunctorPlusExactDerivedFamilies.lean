/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactDerivedCoefficients

/-!
# Global exact derived homology on arbitrary derived diagrams

The global homology comparison applies to actual derived diagrams. Original
diagram transformations, coefficient transformations, and reindexing retain
their original morphisms; no uniform lower bound is imposed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wC wD uS vS uT vT

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {S : Type uS} [Category.{vS} S] {T : Type uT} [Category.{vT} T]

/-- **Global homology chart on an actual derived diagram.**

For additive homology-preserving \(F:C\to D\), with enough injectives in \(C\),
and \(A:S\to D^+(C)\), the native chart is
\(H_D^n(R^+F(A_s))\simeq F(H_C^n(A_s))\), naturally in \(s\).

Source: derived here.
-/
def rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso
    (A : S ⥤ DerivedCategory.Plus C) (n : ℤ) :
    A ⋙ F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      A ⋙ DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerLeft A (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n)

/-- **Actual component of the global family chart.**

For \(A:S\to D^+(C)\), the forward family component is
\((A^*\rho_F^n)_s=\rho_F^n(A_s)\).

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_hom_app
    (A : S ⥤ DerivedCategory.Plus C) (n : ℤ) (s : S) :
    (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).hom.app s =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).hom.app (A.obj s) :=
  rfl

/-- **Inverse component of the global family chart.**

The inverse actual component is
\((A^*\rho_F^n)^{-1}_s=\rho_F^n(A_s)^{-1}\).

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_inv_app
    (A : S ⥤ DerivedCategory.Plus C) (n : ℤ) (s : S) :
    (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).inv.app s =
      (rightDerivedFunctorPlusExactDerivedHomologyNatIso F n).inv.app (A.obj s) :=
  rfl

/-- **Global homology of an actual diagram transformation.**

For an original \(\theta:A\to B\) of derived diagrams,
\(\rho_F^n(B_s)\circ H_D^n(R^+F(\theta_s))
 =F(H_C^n(\theta_s))\circ\rho_F^n(A_s)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_map
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) (n : ℤ) (s : S) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map (θ.app s)) ≫
        (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F B n).hom.app s =
      (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).hom.app s ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map (θ.app s)) :=
  rightDerivedFunctorPlusExactDerivedHomologyNatIso_hom_naturality F n (θ.app s)

/-- **Coefficient map on an actual derived family.**

For additive homology-preserving \(G\) and \(\tau:F\to G\), the actual family
component satisfies
\(\rho_G^n(A_s)\circ H_D^n(R^+\tau_{A_s})
 =\tau_{H_C^nA_s}\circ\rho_F^n(A_s)\).

Source: derived here.
-/
@[reassoc]
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_coefficient
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : S ⥤ DerivedCategory.Plus C) (n : ℤ) (s : S) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app (A.obj s)) ≫
        (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso G A n).hom.app s =
      (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).hom.app s ≫
        τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj (A.obj s)) :=
  rightDerivedFunctorPlusExactDerivedHomologyNatIso_coefficient_app τ n (A.obj s)

/-- **Simultaneous actual family and coefficient maps.**

For \(\tau:F\to G\) and \(\theta:A\to B\), global homology retains
\(G(H_C^n\theta_s)\circ\tau_{H_C^nA_s}\circ\rho_F^n(A_s)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_mixed_map
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) (n : ℤ) (s : S) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (τ.rightDerivedFunctorPlus.app (A.obj s)) ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (G.rightDerivedFunctorPlus.map (θ.app s)) ≫
      (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso G B n).hom.app s =
    (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).hom.app s ≫
      τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj (A.obj s)) ≫
      G.map ((DerivedCategory.Plus.homologyFunctor C n).map (θ.app s)) :=
  rightDerivedFunctorPlusExactDerivedHomologyNatIso_mixed_map τ n (θ.app s)

/-- **Reindexing the global derived homology chart.**

For \(u:T\to S\) and \(A:S\to D^+(C)\), the actual reindexed comparison is
\(((u\circ A)^*\rho_F^n)_t=(A^*\rho_F^n)_{u(t)}\).

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso_reindex_app
    (u : T ⥤ S) (A : S ⥤ DerivedCategory.Plus C) (n : ℤ) (t : T) :
    (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F (u ⋙ A) n).app t =
      (rightDerivedFunctorPlusExactDerivedFamilyHomologyNatIso F A n).app (u.obj t) :=
  rfl

end CategoryTheory.Functor
