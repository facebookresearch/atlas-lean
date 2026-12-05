/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopCellMaps
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopComparison

/-!
# Successor comparison after adjoining the original endpoint

Adjoining an endpoint transports an original nonmaximal attachment by its
actual successor-target isomorphism. The original index embedding and cell
square give the completed index embedding and cell square, with the actual
comparison component at the completed successor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w t ν

variable {C : Type u} [Category.{v} C]
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  (s : RelativeCellComplex.{ν} (fun _ : O => g) f)
  (t : RelativeCellComplex.{ν} (fun _ : O => g) f')
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "S" => complete g s emptySource emptyTarget hSource hTarget
local notation "T" => complete g t emptySource emptyTarget hSource hTarget

variable (j : O) (hj : ¬ IsMax j)

local notation "os" => s.attachCells j hj
local notation "ot" => t.attachCells j hj
local notation "cs" => RelativeCellComplex.attachCells S (j : WithTop O) (old_notMax j)
local notation "ct" => RelativeCellComplex.attachCells T (j : WithTop O) (old_notMax j)
local notation "eS" => indexEquiv g s emptySource emptyTarget hSource hTarget j hj
local notation "eT" => indexEquiv g t emptySource emptyTarget hSource hTarget j hj
local notation "mS" => Arrow.Hom.right (Iso.hom (oldStepIso s.toTransfiniteCompositionOfShape j hj))
local notation "mT" => Arrow.Hom.right (Iso.hom (oldStepIso t.toTransfiniteCompositionOfShape j hj))

/-- The completed index embedding decodes, uses the supplied embedding, then encodes. -/
def completedIndex (φ : (os).ι ↪ (ot).ι) : (cs).ι ↪ (ct).ι :=
  ((eS).toEmbedding.trans φ).trans (eT).symm.toEmbedding

/-- Decoding the target occurrence gives the original embedding on the same index. -/
theorem completedIndex_readback (φ : (os).ι ↪ (ot).ι) (x : (cs).ι) :
    (eT) (completedIndex g s t emptySource emptyTarget hSource hTarget j hj φ x) =
      φ ((eS) x) :=
  (eT).apply_symm_apply _

/-- Original generator labels transfer through the two actual index charts. -/
theorem completedIndex_label (embed : (os).ι ↪ (ot).ι)
    (labels : ∀ rawIndex, (os).π rawIndex = (ot).π (embed rawIndex)) (x : (os).ι) :
    (cs).π ((eS).symm x) = (ct).π ((eT).symm (embed x)) := by
  let attachS := attachment_old g s emptySource emptyTarget hSource hTarget j hj
  let attachT := attachment_old g t emptySource emptyTarget hSource hTarget j hj
  let stepS := oldStepIso s.toTransfiniteCompositionOfShape j hj
  let stepT := oldStepIso t.toTransfiniteCompositionOfShape j hj
  have fromS := transportedAttachment_label (os) stepS (cs) attachS
    ((eS).symm x) x ((eS).apply_symm_apply x)
  have fromT := transportedAttachment_label (ot) stepT (ct) attachT
    ((eT).symm (embed x)) (embed x) ((eT).apply_symm_apply (embed x))
  exact fromS.trans ((labels x).trans fromT.symm)

variable (α : s.F ⟶ t.F) (q : Y ⟶ Y')
  (hq : ∀ i, s.incl.app i ≫ q = α.app i ≫ t.incl.app i)

local notation "Δ" => comparison (Cocone.mk Y s.incl) (Cocone.mk Y' t.incl) α q hq

/-- The actual successor-target transports commute with the original stage comparison. -/
theorem completedSuccessor_compare :
    (mS) ≫ (Δ).app (Order.succ (j : WithTop O)) = α.app (Order.succ j) ≫ (mT) :=
  (Δ).naturality (eqToHom (WithTop.succ_coe_of_not_isMax hj).symm)

/-- Transport the original cell square through both actual completed successor arrows. -/
theorem completedCell_compare (φ : (os).ι ↪ (ot).ι)
    (hLabel : ∀ rawIndex, (os).π rawIndex = (ot).π (φ rawIndex)) (x : (os).ι)
    (hx : (os).cell x ≫ α.app (Order.succ j) =
      eqToHom (congrArg B (hLabel x)) ≫ (ot).cell (φ x)) :
    (cs).cell ((eS).symm x) ≫ (Δ).app (Order.succ (j : WithTop O)) =
      eqToHom (congrArg B
        (completedIndex_label g s t emptySource emptyTarget hSource hTarget j hj φ hLabel x)) ≫
          (ct).cell ((eT).symm (φ x)) := by
  let attachS := attachment_old g s emptySource emptyTarget hSource hTarget j hj
  let attachT := attachment_old g t emptySource emptyTarget hSource hTarget j hj
  let stepS := oldStepIso s.toTransfiniteCompositionOfShape j hj
  let stepT := oldStepIso t.toTransfiniteCompositionOfShape j hj
  let xS := (eS).symm x
  let xT := (eT).symm (φ x)
  let labelS := transportedAttachment_label (os) stepS (cs) attachS
    xS x ((eS).apply_symm_apply x)
  let labelT := transportedAttachment_label (ot) stepT (ct) attachT
    xT (φ x) ((eT).apply_symm_apply (φ x))
  let label := completedIndex_label g s t emptySource emptyTarget hSource hTarget j hj φ hLabel x
  have leftCell := transportedAttachment_cell (os) stepS (cs) attachS
    xS x ((eS).apply_symm_apply x)
  have rightCell := transportedAttachment_cell (ot) stepT (ct) attachT
    xT (φ x) ((eT).apply_symm_apply (φ x))
  have casts : eqToHom (congrArg B labelS) ≫ eqToHom (congrArg B (hLabel x)) =
      eqToHom (congrArg B label) ≫ eqToHom (congrArg B labelT) :=
    (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  let upper := (Δ).app (Order.succ (j : WithTop O))
  let castSmall : B ((cs).π xS) ⟶ B ((os).π x) := eqToHom (congrArg B labelS)
  let castOriginal : B ((os).π x) ⟶ B ((ot).π (φ x)) := eqToHom (congrArg B (hLabel x))
  let castTarget : B ((cs).π xS) ⟶ B ((ct).π xT) := eqToHom (congrArg B label)
  let castLarge : B ((ct).π xT) ⟶ B ((ot).π (φ x)) := eqToHom (congrArg B labelT)
  let fromSmall : s.F.obj (Order.succ j) ⟶ (S).F.obj (Order.succ (j : WithTop O)) := (mS)
  let fromLarge : t.F.obj (Order.succ j) ⟶ (T).F.obj (Order.succ (j : WithTop O)) := (mT)
  let oldCompare : s.F.obj (Order.succ j) ⟶ t.F.obj (Order.succ j) := α.app (Order.succ j)
  have square : fromSmall ≫ upper = oldCompare ≫ fromLarge :=
    completedSuccessor_compare g s t j hj α q hq
  have leftCell' : (cs).cell xS = castSmall ≫ (os).cell x ≫ fromSmall := leftCell
  have rightCell' : (ct).cell xT = castLarge ≫ (ot).cell (φ x) ≫ fromLarge := rightCell
  have oldCell : (os).cell x ≫ oldCompare = castOriginal ≫ (ot).cell (φ x) := hx
  have pre : (cs).cell xS ≫ upper = castSmall ≫ (os).cell x ≫ (fromSmall ≫ upper) :=
    (congrArg (fun m => m ≫ upper) leftCell').trans
      ((Category.assoc _ _ _).trans (congrArg (fun m => castSmall ≫ m) (Category.assoc _ _ _)))
  have step : castSmall ≫ (os).cell x ≫ (fromSmall ≫ upper) =
      castSmall ≫ (os).cell x ≫ oldCompare ≫ fromLarge :=
    congrArg (fun m => castSmall ≫ (os).cell x ≫ m) square
  have changeCell : castSmall ≫ (os).cell x ≫ oldCompare ≫ fromLarge =
      castSmall ≫ (castOriginal ≫ (ot).cell (φ x)) ≫ fromLarge :=
    congrArg (fun m => castSmall ≫ m) ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m => m ≫ fromLarge) oldCell))
  have changeCasts : castSmall ≫ (castOriginal ≫ (ot).cell (φ x)) ≫ fromLarge =
      castTarget ≫ castLarge ≫ (ot).cell (φ x) ≫ fromLarge := by
    have first : castSmall ≫ (castOriginal ≫ (ot).cell (φ x)) ≫ fromLarge =
        (castSmall ≫ castOriginal) ≫ (ot).cell (φ x) ≫ fromLarge := by
      simp only [Category.assoc]
    exact first.trans ((congrArg (fun m => m ≫ (ot).cell (φ x) ≫ fromLarge) casts).trans
      (Category.assoc _ _ _))
  exact pre.trans (step.trans (changeCell.trans (changeCasts.trans
    (congrArg (fun m => castTarget ≫ m) rightCell'.symm))))

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
