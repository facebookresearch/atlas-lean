/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module

import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparison
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
This client uses an arbitrary site and independent object, morphism and coefficient universes.
The only sheaf hypotheses are the native ones needed to define cohomology and derived global
sections. It constructs the comparison from the actual constant-sheaf/global-section adjunction.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
universe u v w

namespace DerivedHomComparisonSiteClient

variable {B : Type u} [Category.{v} B] (J : GrothendieckTopology B)
  [HasSheafify J AddCommGrpCat.{w}] [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]

/-- The actual native adjunction constructs the comparison on every sheaf and natural degree. -/
def comparison (Q : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    letI : (Sheaf.Γ J AddCommGrpCat.{w}).Additive :=
      (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive
    Sheaf.H.{w, w, v, u} Q n ≃+
      ((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).obj Q := by
  letI : (Sheaf.Γ J AddCommGrpCat.{w}).Additive :=
    (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive
  exact (((constantSheafΓAdj J AddCommGrpCat.{w}).extRightDerivedIso n).app
    Q).addCommGroupIsoToAddEquiv

/-- Naturality uses the original cohomology map, with its coefficient universe explicit. -/
theorem comparison_naturality {Q Q' : Sheaf J AddCommGrpCat.{w}} (f : Q ⟶ Q')
    (n : ℕ) (x : Sheaf.H.{w, w, v, u} Q n) :
    letI : (Sheaf.Γ J AddCommGrpCat.{w}).Additive :=
      (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive
    comparison J Q' n (Sheaf.H.map.{w, w, v, u} f n x) =
      ((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).map f (comparison J Q n x) := by
  letI : (Sheaf.Γ J AddCommGrpCat.{w}).Additive :=
    (constantSheafΓAdj J AddCommGrpCat.{w}).right_adjoint_additive
  let i := (constantSheafΓAdj J AddCommGrpCat.{w}).extRightDerivedIso n
  change i.hom.app Q' (Sheaf.H.map.{w, w, v, u} f n x) =
    ((Sheaf.Γ J AddCommGrpCat.{w}).rightDerived n).map f (i.hom.app Q x)
  exact ConcreteCategory.congr_hom (i.hom.naturality f) x

end DerivedHomComparisonSiteClient
