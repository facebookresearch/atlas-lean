/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Abelian coefficients on the small étale site

For a scheme in universe `u` and an independent coefficient universe `w`,
sheaves with values in `AddCommGrpCat.{max u w}` admit sheafification and
form a Grothendieck abelian category. Their Ext groups are represented in
the same coefficient universe, and global sections form an additive
functor. The affine étale subsite computes these structures at the common
coefficient universe.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u})

private instance commonAffineSmall :
    EssentiallySmall.{max u w} X.AffineEtale := by
  let e₀ := equivSmallModel.{u} X.AffineEtale
  exact EssentiallySmall.mk'
    (e₀.trans
      (AsSmall.equiv :
        SmallModel.{u} X.AffineEtale ≌ AsSmall.{w} (SmallModel.{u} X.AffineEtale)))

private instance commonAffineSheafify :
    HasSheafify (Scheme.AffineEtale.topology X) AddCommGrpCat.{max u w} :=
  hasSheafifyEssentiallySmallSite.{u, max u w, u + 1, (max u w) + 1, max u w} _ _

private instance commonRestrictionEquivalence :
    ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
      AddCommGrpCat.{max u w} (Scheme.AffineEtale.topology X)
      X.smallEtaleTopology).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense.{u}
    (Scheme.AffineEtale.Spec X) (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology AddCommGrpCat.{max u w}

/-- Abelian-group presheaves on the small étale site admit sheafification
at the common scheme and coefficient universe. -/
instance hasSheafify_smallEtaleTopology_addCommGrpCat :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{max u w} :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology (Scheme.AffineEtale.Spec X)

private instance commonAffineGrothendieck :
    IsGrothendieckAbelian.{max u w}
      (Sheaf (Scheme.AffineEtale.topology X) AddCommGrpCat.{max u w}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall
    (Scheme.AffineEtale.topology X) AddCommGrpCat.{max u w}

/-- Abelian sheaves on the small étale site form a Grothendieck abelian
category at the common scheme and coefficient universe. -/
instance isGrothendieckAbelian_sheaf_smallEtaleTopology_addCommGrpCat :
    IsGrothendieckAbelian.{max u w}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :=
  IsGrothendieckAbelian.of_equivalence
    (((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous
      AddCommGrpCat.{max u w} (Scheme.AffineEtale.topology X)
      X.smallEtaleTopology).asEquivalence.symm)

/-- Ext groups of abelian sheaves on the small étale site have carriers
in the common coefficient universe. -/
instance hasExt_sheaf_smallEtaleTopology_addCommGrpCat :
    HasExt.{max u w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :=
  hasExt_of_enoughInjectives _

/-- Global sections of abelian sheaves on the small étale site preserve
sums and zero morphisms. -/
instance additive_Γ_smallEtaleTopology_addCommGrpCat :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).Additive :=
  (constantSheafΓAdj X.smallEtaleTopology
    AddCommGrpCat.{max u w}).right_adjoint_additive

end AlgebraicGeometry.Scheme
