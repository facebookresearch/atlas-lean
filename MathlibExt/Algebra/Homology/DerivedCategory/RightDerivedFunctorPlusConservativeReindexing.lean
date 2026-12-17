/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusConservativeFamilies

/-!
# Reindexing conservative exact derived diagrams

Reindexing retains the actual original component morphisms. Conservative exact
right-derived functors detect their invertibility and their objectwise homology
conditions after every reindexing, including maps between reindexing functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD wC wD uS vS uT vT

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
    {S : Type uS} [Category.{vS} S] {T : Type uT} [Category.{vT} T]

/-- **Reindexed original derived transformation.**

For \(u:T\to S\) and \(\theta:A\to B\) between diagrams in \(D^+(C)\),
the reindexed map has component \((u^*\theta)_t=\theta_{u(t)}\).

Source: derived here.
-/
@[simp]
theorem derivedPlus_reindex_map_app (u : T ⥤ S)
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) (t : T) :
    (whiskerLeft u θ).app t = θ.app (u.obj t) :=
  rfl

/-- **Exact derived image of a reindexed transformation.**

For additive homology-preserving \(F:C\to D\) reflecting isomorphisms,
with enough injectives in \(C\), the actual reindexed map satisfies
\((R^+F(u^*\theta))_t=R^+F(\theta_{u(t)})\).

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExact_reindex_map_app (u : T ⥤ S)
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) (t : T) :
    (whiskerRight (whiskerLeft u θ) F.rightDerivedFunctorPlus).app t =
      F.rightDerivedFunctorPlus.map (θ.app (u.obj t)) :=
  rfl

/-- **Componentwise invertibility after reindexing.**

For the same exact conservative \(F\), the actual transformation \(u^*\theta\)
is invertible iff \(R^+F(\theta_{u(t)})\) is invertible for every \(t\in T\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_reindex_isIso_iff (u : T ⥤ S)
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso (whiskerLeft u θ) ↔
      ∀ t : T, IsIso (F.rightDerivedFunctorPlus.map (θ.app (u.obj t))) := by
  simpa only [whiskerLeft_app] using
    (rightDerivedFunctorPlusExact_isIso_family_iff_components F (whiskerLeft u θ))

/-- **Native homology detects a reindexed derived transformation.**

For \(u:T\to S\), an actual diagram map satisfies
\[
u^*\theta\in\mathrm{Iso}\iff
\forall t,n,\ H_C^n(\theta_{u(t)})\in\mathrm{Iso}.
\]

Source: derived here.
-/
theorem derivedPlus_reindex_isIso_iff_homology (u : T ⥤ S)
    {A B : S ⥤ DerivedCategory.Plus C} (θ : A ⟶ B) :
    IsIso (whiskerLeft u θ) ↔
      ∀ t : T, ∀ n : ℤ,
        IsIso ((DerivedCategory.Plus.homologyFunctor C n).map (θ.app (u.obj t))) := by
  simpa only [whiskerLeft_app] using
    (derivedPlus_isIso_family_iff_homology (whiskerLeft u θ))

/-- **Exact derived image of a map between reindexing functors.**

For \(\alpha:u\to v\) and a derived diagram \(A:S\to D^+(C)\), the actual
component of the induced image map is \(R^+F(A(\alpha_t))\).

Source: derived here.
-/
@[simp]
theorem rightDerivedFunctorPlusExact_reindex_transformation_app
    {u v : T ⥤ S} (α : u ⟶ v) (A : S ⥤ DerivedCategory.Plus C) (t : T) :
    (whiskerRight (whiskerRight α A) F.rightDerivedFunctorPlus).app t =
      F.rightDerivedFunctorPlus.map (A.map (α.app t)) :=
  rfl

/-- **Invertibility of an actual reindexing transformation.**

For the same exact conservative \(F\),
\((A\alpha)\in\mathrm{Iso}\iff
\forall t,\ R^+F(A(\alpha_t))\in\mathrm{Iso}\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_reindex_transformation_isIso_iff
    {u v : T ⥤ S} (α : u ⟶ v) (A : S ⥤ DerivedCategory.Plus C) :
    IsIso (whiskerRight α A) ↔
      ∀ t : T, IsIso (F.rightDerivedFunctorPlus.map (A.map (α.app t))) := by
  simpa only [whiskerRight_app] using
    (rightDerivedFunctorPlusExact_isIso_family_iff_components F (whiskerRight α A))

/-- **Objectwise homology criterion on reindexed derived objects.**

For \(u:T\to S\), the reindexed exact derived image is zero objectwise iff
\(\forall t,n,\ H_C^n(A_{u(t)})=0\).

Source: derived here.
-/
theorem rightDerivedFunctorPlusExact_reindex_isZero_iff_homology
    (u : T ⥤ S) (A : S ⥤ DerivedCategory.Plus C) :
    (∀ t : T, IsZero (F.rightDerivedFunctorPlus.obj (A.obj (u.obj t)))) ↔
      ∀ t : T, ∀ n : ℤ,
        IsZero ((DerivedCategory.Plus.homologyFunctor C n).obj (A.obj (u.obj t))) := by
  simpa only [Functor.comp_obj] using
    (rightDerivedFunctorPlusExact_family_isZero_obj_iff_homology F (u ⋙ A))

end CategoryTheory.Functor
