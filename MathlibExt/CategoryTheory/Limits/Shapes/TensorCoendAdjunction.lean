/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoend
public import Mathlib.CategoryTheory.Adjunction.Parametrized

/-!
# The tensor-coend adjunction

A parametrized adjunction gives an ordinary adjunction from the weighted tensor coend to the
functor of cotensors by the weights. The forward transpose restricts to each coend injection;
the inverse transpose descends the inverse mates of the components.

The construction adapts the original compatible realization adjunction from Formal-Math.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe uJ vJ uS vS uC vC

open CategoryTheory Opposite

namespace CategoryTheory.Limits.TensorCoend

variable {J : Type uJ} [Category.{vJ} J] {S : Type uS} [Category.{vS} S]
  {C : Type uC} [Category.{vC} C]
  {T : S ⥤ C ⥤ C} (U : Sᵒᵖ ⥤ C ⥤ C) (K : J ⥤ S)

/-- The right adjoint candidate is the diagram of cotensors by the given weights. -/
@[reducible]
def cotensor : C ⥤ (Jᵒᵖ ⥤ C) := U.flip ⋙ (Functor.whiskeringLeft Jᵒᵖ Sᵒᵖ C).obj K.op

variable {U} (tc : T ⊣₂ U)
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F]

omit [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F] in
/-- The inverse scalar mates of a natural transformation satisfy the coend relation. -/
theorem inverseMates_relation (X : Jᵒᵖ ⥤ C) (Y : C)
    (g : X ⟶ (cotensor U K).obj Y) {i j : J} (α : i ⟶ j) :
    (((diagram T.flip K).obj X).map α.op).app i ≫ tc.homEquiv.symm (g.app (op i)) =
      (((diagram T.flip K).obj X).obj (op j)).map α ≫ tc.homEquiv.symm (g.app (op j)) := by
  have hg := g.naturality α.op
  change X.map α.op ≫ g.app (op i) = g.app (op j) ≫ (U.map (K.map α).op).app Y at hg
  calc
    _ = tc.homEquiv.symm (X.map α.op ≫ g.app (op i)) :=
      (tc.homEquiv_symm_naturality_two (X.map α.op) (g.app (op i))).symm
    _ = tc.homEquiv.symm (g.app (op j) ≫ (U.map (K.map α).op).app Y) :=
      congrArg tc.homEquiv.symm hg
    _ = _ := tc.homEquiv_symm_naturality_one (K.map α) (g.app (op j))

/-- Transpose on each generator by the given tensor–cotensor adjunction and descend the inverse
mates by the coend relation. -/
def homEquiv (X : Jᵒᵖ ⥤ C) (Y : C) :
    ((functor T.flip K).obj X ⟶ Y) ≃ (X ⟶ (cotensor U K).obj Y) := by
  let F := (diagram T.flip K).obj X
  let forward : (coend F ⟶ Y) → (X ⟶ (cotensor U K).obj Y) := fun f =>
    { app j := tc.homEquiv (coend.ι F j.unop ≫ f)
      naturality {i j} α := by
        have hc := coend.condition F α.unop
        change (T.obj (K.obj j.unop)).map (X.map α) ≫ coend.ι F j.unop =
          (T.map (K.map α.unop)).app (X.obj i) ≫ coend.ι F i.unop at hc
        change X.map α ≫ tc.homEquiv (coend.ι F j.unop ≫ f) =
          tc.homEquiv (coend.ι F i.unop ≫ f) ≫ (U.map (K.map α.unop).op).app Y
        calc
          _ = tc.homEquiv ((T.obj (K.obj j.unop)).map (X.map α) ≫ coend.ι F j.unop ≫ f) :=
            (tc.homEquiv_naturality_two (X.map α) (coend.ι F j.unop ≫ f)).symm
          _ = tc.homEquiv ((T.map (K.map α.unop)).app (X.obj i) ≫ coend.ι F i.unop ≫ f) := by
            apply congrArg tc.homEquiv
            simpa only [Category.assoc] using congrArg (fun h => h ≫ f) hc
          _ = _ := tc.homEquiv_naturality_one (K.map α.unop) (coend.ι F i.unop ≫ f) }
  let inverse : (X ⟶ (cotensor U K).obj Y) → (coend F ⟶ Y) := fun g =>
    coend.desc (fun j => tc.homEquiv.symm (g.app (op j)))
      (fun {_ _} α => inverseMates_relation K tc X Y g α)
  exact
    { toFun := forward
      invFun := inverse
      left_inv f := by
        apply coend.hom_ext
        intro j
        change coend.ι F j ≫ coend.desc _ _ = coend.ι F j ≫ f
        rw [coend.ι_desc]
        exact tc.homEquiv.symm_apply_apply (coend.ι F j ≫ f)
      right_inv g := by
        apply NatTrans.ext
        funext j
        change tc.homEquiv (coend.ι F j.unop ≫ coend.desc _ _) = g.app j
        rw [coend.ι_desc]
        exact tc.homEquiv.apply_symm_apply (g.app j) }

/-- The component of the forward mate is obtained by first restricting along that injection. -/
theorem homEquiv_app (X : Jᵒᵖ ⥤ C) (Y : C) (f : (functor T.flip K).obj X ⟶ Y) (j : J) :
    (homEquiv K tc X Y f).app (op j) =
      tc.homEquiv (coend.ι ((diagram T.flip K).obj X) j ≫ f) := rfl

/-- The inverse transpose on every generator is the inverse scalar mate of its component. -/
@[reassoc]
theorem homEquiv_symm_ι (X : Jᵒᵖ ⥤ C) (Y : C) (g : X ⟶ (cotensor U K).obj Y) (j : J) :
    coend.ι ((diagram T.flip K).obj X) j ≫ (homEquiv K tc X Y).symm g =
      tc.homEquiv.symm (g.app (op j)) :=
  coend.ι_desc (F := (diagram T.flip K).obj X) (fun i => tc.homEquiv.symm (g.app (op i)))
    (fun {_ _} α => inverseMates_relation K tc X Y g α) j

/-- The tensor coend is left adjoint to the diagram of the given cotensors. -/
def adjunction : functor T.flip K ⊣ cotensor U K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv K tc
      homEquiv_naturality_left_symm := by
        intro X' X Y h g
        apply coend.hom_ext
        intro j
        rw [homEquiv_symm_ι]
        change tc.homEquiv.symm (h.app (op j) ≫ g.app (op j)) = _
        rw [tc.homEquiv_symm_naturality_two, ← Category.assoc, map_ι, Category.assoc,
          homEquiv_symm_ι]
        rfl
      homEquiv_naturality_right := by
        intro X Y Y' f p
        apply NatTrans.ext
        funext j
        change tc.homEquiv (coend.ι ((diagram T.flip K).obj X) j.unop ≫ f ≫ p) =
          tc.homEquiv (coend.ι ((diagram T.flip K).obj X) j.unop ≫ f) ≫
            (U.obj (op (K.obj j.unop))).map p
        simpa only [Category.assoc] using tc.homEquiv_naturality_three
          p (coend.ι ((diagram T.flip K).obj X) j.unop ≫ f) }

/-- The adjunction uses the explicit generatorwise Hom equivalence, in both directions. -/
theorem adjunction_homEquiv (X : Jᵒᵖ ⥤ C) (Y : C) :
    (adjunction K tc).homEquiv X Y = homEquiv K tc X Y := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]

end CategoryTheory.Limits.TensorCoend
