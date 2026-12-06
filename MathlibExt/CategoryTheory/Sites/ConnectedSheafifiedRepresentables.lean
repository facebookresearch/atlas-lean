/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Yoneda
public import MathlibExt.CategoryTheory.Sites.ConnectedComponentsSheafification

/-!
# Connected components of sheafified representables

On a site with connected covering sieves, the connected components of the sheafification
of a representable presheaf form a singleton. This identification is natural in the
representing object, and the unique component is represented by the image of the identity
section under the sheafification unit. No subcanonicity is required.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf

open Limits Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.IsLocallyConnectedSite] [HasWeakSheafify J (Type (max w v))]
  [HasColimitsOfShape Cᵒᵖ (Type (max w v))]

/-- Taking connected components of the chosen sheafified universe-raised representable gives
one point, naturally in the representing object. This uses the comparison with the presheaf
colimit and the colimit calculation for a corepresentable functor on the opposite category. -/
noncomputable def π₀SheafifiedUliftYonedaIso :
    uliftYoneda.{w} ⋙ (presheafToSheaf J (Type (max w v)) ⋙ π₀ J) ≅
      (Functor.const C).obj (PUnit : Type (max w v)) := by
  refine NatIso.ofComponents (fun X ↦ ?_) (fun _ ↦ Types.isTerminalPUnit.hom_ext _ _)
  let F := coyoneda.obj (op (op X))
  let liftTypes := uliftFunctor.{w, v}
  exact ((colimSheafificationIso J).app (uliftYoneda.{w}.obj X)).symm ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerRight (Coyoneda.objOpOp X).symm liftTypes) ≪≫
    (preservesColimitIso liftTypes F).symm ≪≫
    liftTypes.mapIso (Coyoneda.colimitCoyonedaIso (op (op X))) ≪≫
    (Equiv.ofUnique (ULift.{w} (PUnit : Type v)) (PUnit : Type (max w v))).toIso

/-- The connected components of the sheafified representable at `X` are terminal in `Type`. -/
noncomputable def isTerminalπ₀SheafifiedUliftYoneda (X : C) :
    IsTerminal ((π₀ J).obj ((presheafToSheaf J _).obj (uliftYoneda.{w}.obj X))) :=
  Types.isTerminalPUnit.ofIso ((π₀SheafifiedUliftYonedaIso.{u, v, w} J).app X).symm

/-- The forward comparison sends the component of every section of the sheafified
representable to the unique point. -/
@[simp]
theorem π₀SheafifiedUliftYonedaIso_hom_app_ι (X : C) (U : Cᵒᵖ)
    (s : (sheafify J (uliftYoneda.{w}.obj X)).obj U) :
    (π₀SheafifiedUliftYonedaIso.{u, v, w} J).hom.app X
      (colimit.ι (sheafify J (uliftYoneda.{w}.obj X)) U s) = PUnit.unit :=
  @Subsingleton.elim (PUnit : Type (max w v)) inferInstance _ _

/-- The inverse comparison takes the unique point to the component of the image of `𝟙 X`
under the sheafification unit at `X`. -/
theorem π₀SheafifiedUliftYonedaIso_inv_app_unit (X : C) :
    (π₀SheafifiedUliftYonedaIso.{u, v, w} J).inv.app X PUnit.unit =
      colimit.ι (sheafify J (uliftYoneda.{w}.obj X)) (op X)
        ((toSheafify J (uliftYoneda.{w}.obj X)).app (op X) (ULift.up (𝟙 X))) := by
  apply ((π₀SheafifiedUliftYonedaIso.{u, v, w} J).app X).toEquiv.injective
  exact @Subsingleton.elim (PUnit : Type (max w v)) inferInstance _ _

end CategoryTheory.Sheaf
