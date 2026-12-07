/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Comma.Over.PullbackChangeOfCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! A noninjective base map repeats a label without identifying the points above it. -/

noncomputable section

open CategoryTheory Limits Opposite

namespace PullbackChangeOfCategoryTest

private abbrev F : Type ⥤ Type := uliftFunctor.{0, 0}
private def f : Bool ⟶ Fin 3 := ↾fun b ↦ if b then 1 else 2
private def g : Fin 3 ⟶ Bool := ↾fun i ↦ i == 1
private def q : Fin 4 ⟶ Bool := ↾fun i ↦ i == 0 || i == 3
private abbrev A := Over.mk q
private abbrev A' := (Over.post F).obj A

private def cell {X Y : Type} (a : X ⟶ Y) (E : Over Y) :
    (Over.post F).obj ((Over.pullback a).obj E) ⟶
      (Over.pullback (F.map a)).obj ((Over.post F).obj E) :=
  ((Over.postPullbackStrongTrans F).naturality a.op.toLoc).hom.toNatTrans.app E

private theorem cell_fst {X Y : Type} (a : X ⟶ Y) (E : Over Y) :
    (cell a E).left ≫ pullback.fst (((Over.post F).obj E).hom) (F.map a) =
      F.map (pullback.fst E.hom a) := by
  let := preservesPullbacksOverOfPreservesPullbacks F Y
  exact overPostPullbackIso_hom_app_left_fst F a E

private def point : PUnit ⟶ pullback q (f ≫ g) :=
  pullback.lift (↾fun _ : PUnit ↦ (2 : Fin 4)) (↾fun _ : PUnit ↦ false) (by rfl)

private abbrev mid := (Over.pullback (F.map g)).obj A'
private abbrev out := (Over.pullback (F.map f)).obj mid
private abbrev src := (Over.post F).obj ((Over.pullback (f ≫ g)).obj A)

private def targetPath : src ⟶ out :=
  cell (f ≫ g) A ≫ (Over.pullbackOfHomEqIso (F.map_comp f g)).hom.app A' ≫
    (Over.pullbackComp (F.map f) (F.map g)).hom.app A'

private def sourcePath : src ⟶ out :=
  (Over.post F).map ((Over.pullbackComp f g).hom.app A) ≫
    cell f ((Over.pullback g).obj A) ≫ (Over.pullback (F.map f)).map (cell g A)

private def payload : out.left ⟶ ULift (Fin 4) :=
  pullback.fst mid.hom (F.map f) ≫ pullback.fst A'.hom (F.map g)

private theorem target_payload : targetPath.left ≫ payload = F.map (pullback.fst q (f ≫ g)) := by
  simp only [targetPath, payload, Over.comp_left, Category.assoc]
  erw [Over.pullbackComp_hom_app_fst_fst, Over.pullbackOfHomEqIso_hom_fst, cell_fst]
  rfl

private theorem source_payload : sourcePath.left ≫ payload = F.map (pullback.fst q (f ≫ g)) := by
  simp only [sourcePath, payload, Over.comp_left, Category.assoc]
  erw [DependentBeckChevalley.overPullbackMap_fst_assoc, cell_fst,
    reassoc_of% (cell_fst f ((Over.pullback g).obj A))]
  change F.map _ ≫ F.map _ ≫ F.map _ = F.map _
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (Over.pullbackComp_hom_app_fst_fst f g A)

-- Neither path is evaluated by transferring the value along the new coherence equation.
example : ((F.map point ≫ targetPath.left ≫ payload) (ULift.up PUnit.unit)).down = 2 ∧
    ((F.map point ≫ sourcePath.left ≫ payload) (ULift.up PUnit.unit)).down = 2 ∧
    ((F.map point ≫ targetPath.left ≫ out.hom) (ULift.up PUnit.unit)).down = false ∧
    ((F.map point ≫ sourcePath.left ≫ out.hom) (ULift.up PUnit.unit)).down = false := by
  have hp : point ≫ pullback.fst q (f ≫ g) = (↾fun _ : PUnit ↦ (2 : Fin 4)) :=
    pullback.lift_fst _ _ _
  have hb : point ≫ pullback.snd q (f ≫ g) = (↾fun _ : PUnit ↦ false) :=
    pullback.lift_snd _ _ _
  have hsrc : src.hom = F.map (pullback.snd q (f ≫ g)) := rfl
  rw [target_payload, source_payload, Over.w targetPath, Over.w sourcePath, hsrc,
    ← F.map_comp, ← F.map_comp, hp, hb]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def idPoint : PUnit ⟶ pullback q (𝟙 Bool) :=
  pullback.lift (↾fun _ : PUnit ↦ (3 : Fin 4)) (↾fun _ : PUnit ↦ true) (by rfl)

private def targetUnit : (Over.post F).obj ((Over.pullback (𝟙 Bool)).obj A) ⟶ A' :=
  cell (𝟙 Bool) A ≫ (Over.pullbackOfHomEqIso (F.map_id Bool)).hom.app A' ≫
    Over.pullbackId.hom.app A'

private def sourceUnit : (Over.post F).obj ((Over.pullback (𝟙 Bool)).obj A) ⟶ A' :=
  (Over.post F).map (Over.pullbackId.hom.app A)

example : ((F.map idPoint ≫ targetUnit.left) (ULift.up PUnit.unit)).down = (3 : Fin 4) ∧
    ((F.map idPoint ≫ sourceUnit.left) (ULift.up PUnit.unit)).down = (3 : Fin 4) := by
  have ht : targetUnit.left = F.map (pullback.fst q (𝟙 Bool)) := by
    simp only [targetUnit, Over.comp_left, Over.pullbackId_hom_app_left]
    erw [Over.pullbackOfHomEqIso_hom_fst, cell_fst]
    rfl
  have hs : sourceUnit.left = F.map (pullback.fst q (𝟙 Bool)) := by
    change F.map (Over.pullbackId.hom.app A).left = _
    erw [Over.pullbackId_hom_app_left]
    rfl
  have hp : idPoint ≫ pullback.fst q (𝟙 Bool) = (↾fun _ : PUnit ↦ (3 : Fin 4)) :=
    pullback.lift_fst _ _ _
  rw [ht, hs, ← F.map_comp, hp]
  exact ⟨rfl, rfl⟩

end PullbackChangeOfCategoryTest
