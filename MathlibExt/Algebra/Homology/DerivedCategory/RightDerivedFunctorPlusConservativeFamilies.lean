/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConservative
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusExactSupport

/-!
# Conservative exact right-derived functors on arbitrary diagrams

Actual diagram transformations are invertible precisely when their exact derived
images are invertible. Derived objects and objectwise acyclicity are detected
through native ordinary homology, with no common lower bound on a diagram.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD uS vS

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
    {S : Type uS} [Category.{vS} S]

/-- **Reflection of a zero derived object.**

For additive homology-preserving \(F:C\to D\) reflecting isomorphisms, with
enough injectives in \(C\) and fixed derived categories,
\(R^+F(X)=0\iff X=0\) for \(X\in D^+(C)\); zero denotes a zero object.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isZero_obj_iff
    (X : DerivedCategory.Plus C) :
    IsZero (F.rightDerivedFunctorPlus.obj X) ↔ IsZero X := by
  constructor
  · intro hX
    let f : (0 : DerivedCategory.Plus C) ⟶ X := 0
    haveI : IsIso (F.rightDerivedFunctorPlus.map f) :=
      (Functor.map_isZero F.rightDerivedFunctorPlus
        (isZero_zero (DerivedCategory.Plus C))).isIso hX _
    haveI : IsIso f := isIso_of_reflects_iso f F.rightDerivedFunctorPlus
    exact (isZero_zero (DerivedCategory.Plus C)).of_iso (asIso f).symm
  · exact Functor.map_isZero F.rightDerivedFunctorPlus

/-- **Native homology criterion for the zero derived image.**

For the same exact conservative \(F\), with fixed derived categories,
\(R^+F(X)=0\iff\forall n\in\mathbb Z,\ H_C^n(X)=0\).
These conditions concern objects.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isZero_obj_iff_homology
    (X : DerivedCategory.Plus C) :
    IsZero (F.rightDerivedFunctorPlus.obj X) ↔
      ∀ n : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj X) :=
  (rightDerivedFunctorPlusExact_isZero_obj_iff F X).trans
    (DerivedCategory.Plus.isZero_iff_all_homology_isZero X)

/-- **Invertibility of an actual derived diagram transformation.**

For an arbitrary category \(S\), diagrams \(A,B:S\to D^+(C)\), and
\(\theta:A\to B\), additive homology-preserving \(F:C\to D\) reflecting
isomorphisms detects
\((R^+F)(\theta)\in\mathrm{Iso}\iff\theta\in\mathrm{Iso}\).
Each diagram object has its own lower bound.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_family_map_iff
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso (whiskerRight θ F.rightDerivedFunctorPlus) ↔ IsIso θ := by
  simpa using (isIso_iff_of_reflects_iso θ
    ((whiskeringRight S (DerivedCategory.Plus C) (DerivedCategory.Plus D)).obj
      F.rightDerivedFunctorPlus))

/-- **Componentwise invertibility of an actual derived diagram map.**

Under the same exact conservative hypotheses,
\(\theta\in\mathrm{Iso}\iff
\forall s,\ R^+F(\theta_s)\in\mathrm{Iso}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_family_iff_components
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso θ ↔ ∀ s : S, IsIso (F.rightDerivedFunctorPlus.map (θ.app s)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' (fun s =>
    (rightDerivedFunctorPlusExact_isIso_map_iff F (θ.app s)).symm)

/-- **Ordinary homology detects derived diagram invertibility.**

For an actual diagram transformation \(\theta:A\to B\),
\(\theta\in\mathrm{Iso}\iff
\forall s,n,\ H_C^n(\theta_s)\in\mathrm{Iso}\).
No common lower bound is needed.

Source: derived here.
-/
theorem derivedPlus_isIso_family_iff_homology
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso θ ↔
      ∀ s : S, ∀ n : ℤ,
        IsIso ((DerivedCategory.Plus.homologyFunctor C n).map (θ.app s)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' (fun s => DerivedCategory.Plus.isIso_iff (θ.app s))

/-- **Ordinary homology detects the exact derived diagram image.**

For additive homology-preserving \(F:C\to D\) reflecting isomorphisms, with
enough injectives in \(C\), the actual diagram map \(\theta:A\to B\) satisfies
\[
(R^+F)(\theta)\in\mathrm{Iso}
\iff\forall s,n,\ H_C^n(\theta_s)\in\mathrm{Iso}.
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_family_map_iff_homology
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso (whiskerRight θ F.rightDerivedFunctorPlus) ↔
      ∀ s : S, ∀ n : ℤ,
        IsIso ((DerivedCategory.Plus.homologyFunctor C n).map (θ.app s)) :=
  (rightDerivedFunctorPlusExact_isIso_family_map_iff F θ).trans
    (derivedPlus_isIso_family_iff_homology θ)

/-- **Original complex diagrams detected through the exact derived image.**

For diagrams \(A,B:S\to\mathrm{Ch}^+(C)\) and an original transformation
\(\theta:A\to B\), the localized derived transformation is invertible iff
every original component \(\theta_s\) is a quasi-isomorphism.

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_isIso_original_family_map_iff
    {A B : S ⥤ CochainComplex.Plus C} (θ : A ⟶ B) :
    IsIso (whiskerRight (whiskerRight θ DerivedCategory.Plus.Q)
      F.rightDerivedFunctorPlus) ↔
        ∀ s : S, QuasiIso (θ.app s).hom := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' (fun s =>
    rightDerivedFunctorPlusExactMap_isIso_iff_quasiIso F (θ.app s))

/-- **Objectwise zero detection for an arbitrary derived diagram.**

For \(A:S\to D^+(C)\), the exact conservative \(F\) detects
\((\forall s,\ R^+F(A_s)=0)\iff(\forall s,\ A_s=0)\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_family_isZero_obj_iff
    (A : S ⥤ DerivedCategory.Plus C) :
    (∀ s : S, IsZero (F.rightDerivedFunctorPlus.obj (A.obj s))) ↔
      ∀ s : S, IsZero (A.obj s) :=
  forall_congr' (fun s => rightDerivedFunctorPlusExact_isZero_obj_iff F (A.obj s))

/-- **Objectwise ordinary homology detects the zero derived diagram image.**

For \(A:S\to D^+(C)\), with separate lower bounds, the criterion is
\[
(\forall s,\ R^+F(A_s)=0)\iff(\forall s,n,\ H_C^n(A_s)=0).
\]

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_family_isZero_obj_iff_homology
    (A : S ⥤ DerivedCategory.Plus C) :
    (∀ s : S, IsZero (F.rightDerivedFunctorPlus.obj (A.obj s))) ↔
      ∀ s : S, ∀ n : ℤ,
        IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj (A.obj s)) :=
  forall_congr' (fun s =>
    rightDerivedFunctorPlusExact_isZero_obj_iff_homology F (A.obj s))

end CategoryTheory.Functor
