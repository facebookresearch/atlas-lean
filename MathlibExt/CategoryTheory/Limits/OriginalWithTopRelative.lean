/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopContinuity
public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.Attachments

/-!
# Completing an actual original relative history at its endpoint

Adjoin the supplied endpoint at the new top. At a genuine old successor,
transport the same attachment along the actual successor equality. At an old
maximum the leg to the added top is an isomorphism and has an empty attachment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject.CellularNormalization (emptyAttachCells)

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w t ν

variable {C : Type u} [Category.{v} C]
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y} (c : TransfiniteCompositionOfShape O f)

/-- Retain the literal old map, root, colimit and endpoint after adding the greatest stage. -/
def completeShape : TransfiniteCompositionOfShape (WithTop O) f where
  F := diagram (Cocone.mk Y c.incl)
  isoBot := c.isoBot
  isWellOrderContinuous :=
    let _ : c.F.IsWellOrderContinuous := c.isWellOrderContinuous
    diagramContinuous (Cocone.mk Y c.incl) c.isColimit
  incl := (endpoint (Cocone.mk Y c.incl)).ι
  isColimit := endpointIsColimit (Cocone.mk Y c.incl)
  fac := c.fac

/-- The old successor has identity source and the actual order transport at the target. -/
def oldStepIso (j : O) (hj : ¬ IsMax j) :
    Arrow.mk (c.F.map (homOfLE (Order.le_succ j))) ≅
      Arrow.mk ((completeShape c).F.map (homOfLE (Order.le_succ (j : WithTop O)))) := by
  let D := (completeShape c).F
  let h := WithTop.succ_coe_of_not_isMax hj
  let m : j ⟶ Order.succ j := homOfLE (Order.le_succ j)
  let before : (j : WithTop O) ⟶ ((Order.succ j : O) : WithTop O) :=
    WithTop.coe_mono.functor.map m
  let after : ((Order.succ j : O) : WithTop O) ⟶ Order.succ (j : WithTop O) :=
    eqToHom h.symm
  let e : D.obj ((Order.succ j : O) : WithTop O) ≅ D.obj (Order.succ (j : WithTop O)) :=
    D.mapIso (eqToIso h.symm)
  refine Arrow.isoMk (Iso.refl (c.F.obj j)) e ?_
  change 𝟙 _ ≫ D.map (homOfLE (Order.le_succ (j : WithTop O))) =
    c.F.map m ≫ D.map after
  have hMap : D.map before = c.F.map m := diagram_oldMap (Cocone.mk Y c.incl) m
  have hIndex : (homOfLE (Order.le_succ (j : WithTop O))) = before ≫ after :=
    Subsingleton.elim _ _
  exact (Category.id_comp _).trans ((congrArg D.map hIndex).trans
    ((D.map_comp before after).trans (congrArg (fun a => a ≫ D.map after) hMap)))

/-- At an old maximum, the literal new successor is the isomorphic terminal cocone leg. -/
theorem maxStep_isIso (j : O) (hj : IsMax j) :
    IsIso ((completeShape c).F.map (homOfLE (Order.le_succ (j : WithTop O)))) := by
  let D := (completeShape c).F
  let h := WithTop.succ_coe_of_isMax hj
  let before : (j : WithTop O) ⟶ ⊤ := homOfLE le_top
  let after : (⊤ : WithTop O) ⟶ Order.succ (j : WithTop O) := eqToHom h.symm
  have hT : IsTerminal j := IsTerminal.ofUniqueHom (fun i => homOfLE (by
    obtain hij | hji := le_total i j
    · exact hij
    · exact hj hji)) (fun _ _ => Subsingleton.elim _ _)
  have hIso := c.isColimit.isIso_ι_app_of_isTerminal j hT
  let e := (@asIso C _ _ _ (c.incl.app j) hIso) ≪≫ D.mapIso (eqToIso h.symm)
  have hMap : D.map before = c.incl.app j := diagram_topMap (Cocone.mk Y c.incl) j
  have hIndex : (homOfLE (Order.le_succ (j : WithTop O))) = before ≫ after :=
    Subsingleton.elim _ _
  have he : D.map (homOfLE (Order.le_succ (j : WithTop O))) = e.hom :=
    (congrArg D.map hIndex).trans
      ((D.map_comp before after).trans (congrArg (fun a => a ≫ D.map after) hMap))
  exact he.symm ▸ e.isIso_hom

variable {I : Type t} {A B : I → C} (g : ∀ a, A a ⟶ B a)
  (r : RelativeCellComplex.{ν} (fun _ : O => g) f)
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

/-- The completed successor uses the same original attachment or the actual empty cofans. -/
def completeAttachment (j : WithTop O) (hj : ¬ IsMax j) : AttachCells.{ν} g
    ((completeShape r.toTransfiniteCompositionOfShape).F.map (homOfLE (Order.le_succ j))) := by
  classical
  cases j with
  | top => exact (hj isMax_top).elim
  | coe j =>
    by_cases h : IsMax j
    · let u := (completeShape r.toTransfiniteCompositionOfShape).F.map
        (homOfLE (Order.le_succ (j : WithTop O)))
      exact @emptyAttachCells C _ I A B g _ _ u
        (maxStep_isIso r.toTransfiniteCompositionOfShape j h) _ _
        emptySource emptyTarget hSource hTarget
    · exact (r.attachCells j h).ofArrowIso (oldStepIso r.toTransfiniteCompositionOfShape j h)

/-- Adjoin the actual endpoint without altering the relative history's whole arrow. -/
def complete : RelativeCellComplex.{ν} (fun _ : WithTop O => g) f where
  toTransfiniteCompositionOfShape := completeShape r.toTransfiniteCompositionOfShape
  attachCells := completeAttachment g r emptySource emptyTarget hSource hTarget

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
