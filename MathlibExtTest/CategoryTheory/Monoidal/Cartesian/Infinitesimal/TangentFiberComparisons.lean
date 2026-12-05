/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiberComparisons

/-! Consumer tests for generalized fiber pullbacks and equalizers in `Type`. The pullback uses
nonidentity maps on the parameter objects and a different pullback on the ambient objects. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed PointedTangent

namespace PointedTangentFiberComparisonTest

noncomputable section

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false
private def parity : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 2 == 1
private def neg : (Bool : Type) ⟶ Bool := ↾Bool.not
private def forget : (Bool : Type) ⟶ PUnit := ↾fun _ ↦ PUnit.unit

section Pullback

private abbrev leftPoint := Arrow.mk parity
private abbrev rightPoint := Arrow.mk (𝟙 (Bool : Type))
private abbrev common := Arrow.mk forget

private def leftSquare : leftPoint ⟶ common := Arrow.homMk parity forget rfl
private def rightSquare : rightPoint ⟶ common := Arrow.homMk neg forget rfl

/-- The parameters satisfy `parity n = !b`, while the two ambient Booleans can vary
independently. The vertex family sends `(n,b)` to `(parity n,b)`. -/
private abbrev vertexMap : pullback parity neg ⟶ pullback forget forget :=
  pullback.lift (pullback.fst parity neg ≫ parity) (pullback.snd parity neg) rfl

private abbrev vertex := Arrow.mk vertexMap

private def toLeft : vertex ⟶ leftPoint :=
  Arrow.homMk (pullback.fst parity neg) (pullback.fst forget forget)
    (pullback.lift_fst _ _ _).symm

private def toRight : vertex ⟶ rightPoint :=
  Arrow.homMk (pullback.snd parity neg) (pullback.snd forget forget) (by
    change pullback.snd parity neg ≫ 𝟙 (Bool : Type) = vertexMap ≫ pullback.snd forget forget
    simp)

private theorem legs_comm : toLeft ≫ leftSquare = toRight ≫ rightSquare := by
  apply Arrow.hom_ext
  · exact pullback.condition
  · exact pullback.condition

private theorem tangentPullback :
    IsPullback (fiberSquareMap atFalse toLeft) (fiberSquareMap atFalse toRight)
      (fiberSquareMap atFalse leftSquare) (fiberSquareMap atFalse rightSquare) :=
  fiberIsPullback atFalse legs_comm
    (IsPullback.of_hasPullback parity neg) (IsPullback.of_hasPullback forget forget)

example : tangentPullback.isoPullback.hom ≫ pullback.fst _ _ ≫ fiberBase atFalse parity =
    fiberBase atFalse vertexMap ≫ pullback.fst parity neg := by
  rw [IsPullback.isoPullback_hom_fst_assoc]
  exact fiberMap_base _ _ _ _

example : tangentPullback.isoPullback.hom ≫ pullback.snd _ _ ≫
    fiberPath atFalse (𝟙 (Bool : Type)) =
    fiberPath atFalse vertexMap ≫ (ihom (Bool : Type)).map (pullback.snd forget forget) := by
  rw [IsPullback.isoPullback_hom_snd_assoc]
  exact fiberMap_path _ _ _ _

example : tangentPullback.isoPullback.inv ≫ fiberSquareMap atFalse toLeft = pullback.fst _ _ :=
  IsPullback.isoPullback_inv_fst _

example : tangentPullback.isoPullback.inv ≫ fiberSquareMap atFalse toRight = pullback.snd _ _ :=
  IsPullback.isoPullback_inv_snd _

end Pullback

section Equalizer

private def constFalse : (ℕ : Type) ⟶ Bool := ↾fun _ ↦ false

private def idSquare {X Y : Type} (f : X ⟶ Y) :
    Arrow.mk (𝟙 X) ⟶ Arrow.mk (𝟙 Y) := Arrow.homMk f f (by simp)

private theorem parallelCondition : idSquare (equalizer.ι parity constFalse) ≫ idSquare parity =
    idSquare (equalizer.ι parity constFalse) ≫ idSquare constFalse := by
  apply Arrow.hom_ext <;> exact equalizer.condition _ _

private def evenFiberIso := fiberEqualizerIso atFalse parallelCondition
  (equalizerIsEqualizer parity constFalse) (equalizerIsEqualizer parity constFalse)

example : evenFiberIso.hom ≫ equalizer.ι _ _ =
    fiberSquareMap atFalse (idSquare (equalizer.ι parity constFalse)) :=
  fiberEqualizerIso_hom_ι atFalse parallelCondition
    (equalizerIsEqualizer parity constFalse) (equalizerIsEqualizer parity constFalse)

example : evenFiberIso.inv ≫ fiberSquareMap atFalse (idSquare (equalizer.ι parity constFalse)) =
    equalizer.ι _ _ :=
  fiberEqualizerIso_inv_ι atFalse parallelCondition
    (equalizerIsEqualizer parity constFalse) (equalizerIsEqualizer parity constFalse)

end Equalizer

end

end PointedTangentFiberComparisonTest
