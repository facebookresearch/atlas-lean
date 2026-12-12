/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Whole internal-Hom bifunctors under actual natural parameter isomorphisms

Both parameters are changed through the same actual natural isomorphism.
Contravariance uses its original inverse; covariance uses its original
forward map. Standard functor whiskering supplies the whole bifunctor
isomorphism and both naturality squares with independent universes.
-/

noncomputable section
universe uE vE uC vC
open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace CategoryTheory.MonoidalClosed
variable {E : Type uE} [Category.{vE} E]
  {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [MonoidalClosed C]

/-- The SAME parameter functor feeds both actual internal-Hom variables. -/
def parameterBifunctor (P : E ⥤ C) : Eᵒᵖ ⥤ E ⥤ C :=
  P.op ⋙ internalHom ⋙ (Functor.whiskeringLeft E C C).obj P

/-- The original natural parameter isomorphism constructs a whole two-variable internal-Hom isomorphism. -/
def parameterBifunctorIso {P Q : E ⥤ C} (α : P ≅ Q) : parameterBifunctor P ≅ parameterBifunctor Q :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (NatIso.op α.symm) internalHom)
      ((Functor.whiskeringLeft E C C).obj P) ≪≫
    Functor.isoWhiskerLeft (Q.op ⋙ internalHom) ((Functor.whiskeringLeft E C C).mapIso α)

/-- The complete component uses the SAME original inverse source leg and forward target leg. -/
theorem parameterBifunctorIso_hom_app {P Q : E ⥤ C} (α : P ≅ Q) (A X : E) :
    ((parameterBifunctorIso α).hom.app (op A)).app X =
      (pre (α.inv.app A)).app (P.obj X) ≫ (ihom (Q.obj A)).map (α.hom.app X) := rfl

end CategoryTheory.MonoidalClosed
