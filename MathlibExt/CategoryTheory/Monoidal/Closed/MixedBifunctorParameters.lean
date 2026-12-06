/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Monoidal.Closed.NaturalBifunctorParameters

/-!
# Whole internal Hom under distinct actual natural parameter isomorphisms

The source and target parameter functors may differ. Contravariance uses
the actual inverse source leg, and covariance the actual forward target
leg. Ordinary functor whiskering constructs the complete isomorphism and
its two-variable component with independent category and Hom universes.
-/

noncomputable section
universe uE vE uC vC
open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace CategoryTheory.MonoidalClosed
variable {E : Type uE} [Category.{vE} E]
  {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Distinct actual source and target parameters feed the SAME whole internal-Hom bifunctor. -/
def mixedParameterBifunctor (P R : E ⥤ C) : Eᵒᵖ ⥤ E ⥤ C :=
  P.op ⋙ internalHom ⋙ (Functor.whiskeringLeft E C C).obj R

/-- Two genuine natural parameter isomorphisms construct the SAME complete mixed internal-Hom comparison. -/
def mixedParameterBifunctorIso {P Q R S : E ⥤ C} (α : P ≅ Q) (β : R ≅ S) :
    mixedParameterBifunctor P R ≅ mixedParameterBifunctor Q S :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (NatIso.op α.symm) internalHom)
      ((Functor.whiskeringLeft E C C).obj R) ≪≫
    Functor.isoWhiskerLeft (Q.op ⋙ internalHom) ((Functor.whiskeringLeft E C C).mapIso β)

/-- Every complete component keeps the actual inverse source leg and actual forward target leg. -/
theorem mixedParameterBifunctorIso_hom_app {P Q R S : E ⥤ C} (α : P ≅ Q) (β : R ≅ S) (A X : E) :
    ((mixedParameterBifunctorIso α β).hom.app (op A)).app X =
      (pre (α.inv.app A)).app (R.obj X) ≫ (ihom (Q.obj A)).map (β.hom.app X) := rfl

end CategoryTheory.MonoidalClosed
