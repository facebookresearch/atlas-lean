/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorIdentity
public import MathlibExt.Algebra.Homology.HomotopyCategory.MapFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientCoherence

/-!
# Identity coefficient comparisons of supplied resolutions

For supplied projective resolution families $P$ and $Q$, let $c_{P,Q}$ be their identity-base
comparison in the homotopy category. Identity coefficient transport retains this comparison:
$\chi_{\mathrm{Id},X}=c_{P,Q,X}\iota_{P_X}$, where $\iota$ is the identity comparison on
homotopy classes. The equality is natural in $X$ and retains the identity unitors.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let $P_X\to X$ and $Q_X\to X$ be supplied projective-resolution families in an abelian category.
In its homotopy category let $c_{P,Q,X}:P_X\cong Q_X$ be augmentation comparison,
$\iota_{P_X}:\overline{\mathrm{Id}}(P_X)\cong P_X$ identity coefficient comparison, and
$\chi_{\mathrm{Id},X}:\overline{\mathrm{Id}}(P_X)\cong Q_X$ the supplied coefficient comparison.
These maps satisfy $\chi_{\mathrm{Id},X}=c_{P,Q,X}\iota_{P_X}$.

Source: derived here.
-/
theorem suppliedCoefficientComparison_id_app (P Q : ∀ X : C, ProjectiveResolution X) (X : C) :
    (suppliedCoefficientComparison (𝟭 C) P Q).hom.app X =
      (Functor.mapHomotopyCategoryIdIso (.down ℕ)).hom.app ((suppliedModels P).obj X) ≫
        (suppliedComparison P Q).hom.app X := by
  rw [suppliedCoefficientComparison_hom_app,
    Functor.mapHomotopyCategoryIdIso_original_hom, suppliedComparison_hom_app,
    ← (HomotopyCategory.quotient C _).map_comp]
  let φ := Hom.cast (Hom.comp (Functor.mapProjectiveResolutionIdHom (P X))
    (liftHom (𝟙 X) (P X) (Q X))) (Category.id_comp (𝟙 X))
  exact HomotopyCategory.eq_of_homotopy _ _
    (liftHomotopy (𝟙 X) _ _
      (liftHom (𝟙 X) ((𝟭 C).mapProjectiveResolution (P X)) (Q X)).hom_comp_π φ.hom_comp_π)

/-- Let $P_X\to X$ and $Q_X\to X$ be supplied projective-resolution families in an abelian category.
In its homotopy category let $c_{P,Q,X}:P_X\cong Q_X$ be augmentation comparison,
$\iota_{P_X}:\overline{\mathrm{Id}}(P_X)\cong P_X$ identity coefficient comparison, and
$\chi_{\mathrm{Id},X}:\overline{\mathrm{Id}}(P_X)\cong Q_X$ the supplied coefficient comparison.
As natural transformations in $X$, they satisfy $\chi_{\mathrm{Id}}=c_{P,Q}\iota_P$, with the
functor unitors included.

Source: derived here.
-/
theorem suppliedCoefficientComparison_id (P Q : ∀ X : C, ProjectiveResolution X) :
    (suppliedCoefficientComparison (𝟭 C) P Q).hom ≫ (Functor.leftUnitor (suppliedModels Q)).hom =
      whiskerLeft (suppliedModels P) (Functor.mapHomotopyCategoryIdIso (.down ℕ)).hom ≫
        (Functor.rightUnitor (suppliedModels P)).hom ≫ (suppliedComparison P Q).hom := by
  ext X
  simpa only [NatTrans.comp_app, Functor.leftUnitor, Functor.rightUnitor, whiskerLeft,
    Category.id_comp, Category.comp_id] using suppliedCoefficientComparison_id_app P Q X

end CategoryTheory.ProjectiveResolution
