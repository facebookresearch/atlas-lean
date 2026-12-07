/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSlice
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
Three independently supplied block maps over the same nonzero base define a fork in
`Over`. Reading the actual lift gives the three distinct mixed products. An incompatible
block map fails an actual overlap projection although its base is the same.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple

namespace HigherTupleWidePullbackFactorSliceTests

open HigherTupleWidePullbackFactorFamilyTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev slicebase := D Base
private abbrev pieces (i : Fin 3) : Over slicebase := Over.mk (piece i).base
private abbrev intersections (ij : Fin 3 × Fin 3) : Over slicebase :=
  Over.mk (overlap ij.1 ij.2).base
private abbrev maps := wideTupleFactorSliceMaps (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit
private abbrev fork := wideTupleFactorSliceFork (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit full pieceLimit
private abbrev forkLimit := wideTupleFactorSliceIsLimit (ringArrows (Fin 3)) 2 2
  blocks piece overlap overlapLimit full fullLimit pieceLimit cover

private abbrev stage := Over.mk basePoint
private def blockPoint (i : Fin 3) : stage ⟶ pieces i :=
  Over.homMk (localInput i) (input_base (incl i) false)
private def intoPieces : stage ⟶ ∏ᶜ pieces := Pi.lift blockPoint

private theorem equalized : intoPieces ≫ maps.1 = intoPieces ≫ maps.2 := by
  apply Pi.hom_ext
  rintro ⟨i, j⟩
  simp only [wideTupleFactorSliceMaps, Category.assoc, Pi.lift_comp_π,
    Pi.lift_comp_π_assoc, intoPieces]
  apply Over.OverMorphism.ext
  change localInput i ≫ select (left i j) = localInput j ≫ select (right i j)
  exact datum.point_overlap i j

private abbrev inputFork := Fork.ofι intoPieces equalized
private abbrev actualLift := forkLimit.lift inputFork

private theorem packed :
    forkFamily (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit inputFork = datum := by
  apply WideTupleFactorFamilyData.ext
  · rfl
  · funext a
    change (intoPieces ≫ Pi.π pieces a).left = localInput a
    rw [intoPieces, Pi.lift_comp_π]
    rfl

private theorem liftFactor (i : Fin 3) : actualLift.left ≫ full.π i = factorPoint false i := by
  change (comparison.symm (forkFamily (ringArrows (Fin 3)) 2 2 blocks piece overlap
    overlapLimit inputFork)) ≫ full.π i = _
  rw [packed]
  change glueFamily (ringArrows (Fin 3)) 2 2 blocks piece overlap overlapLimit
    cover full fullLimit datum ≫ full.π i = _
  rw [glueFamily, WidePullbackCone.IsLimit.lift_π]
  unfold chosenLeg
  exact input_factor (incl (Classical.choose (cover i))) false
    ⟨i, Classical.choose_spec (cover i)⟩

example : mixed (actualLift.left ≫ full.π 0) = 384 ∧
    mixed (actualLift.left ≫ full.π 1) = 256 ∧ mixed (actualLift.left ≫ full.π 2) = 128 := by
  rw [liftFactor 0, liftFactor 1, liftFactor 2]
  simp only [mixed, point_coord]
  decide

private def changedBlockPoint (i : Fin 3) : stage ⟶ pieces i :=
  Over.homMk (input (incl i) (i == 0)) (input_base (incl i) (i == 0))
private def changedPieces : stage ⟶ ∏ᶜ pieces := Pi.lift changedBlockPoint

example : changedPieces ≫ maps.1 ≠ changedPieces ≫ maps.2 := by
  intro h
  have h01 := congrArg (fun m ↦ (m ≫ Pi.π intersections (0, 2)).left) h
  simp only [wideTupleFactorSliceMaps, Category.assoc, Pi.lift_comp_π,
    Pi.lift_comp_π_assoc, changedPieces, Over.comp_left] at h01
  change input (incl 0) true ≫ select (left 0 2) = input (incl 2) false ≫ select (right 0 2) at h01
  have bad := congrArg (fun z : T ⟶ (overlap 0 2).pt ↦ mixed (z ≫ (overlap 0 2).π common)) h01
  simp only [Category.assoc, widePullbackTupleFactorMap_π] at bad
  rw [input_factor (incl 0) true (left 0 2 common),
    input_factor (incl 2) false (right 0 2 common)] at bad
  simp only [mixed, point_coord] at bad
  exact (by decide : values true 1 0 * values true 1 1 ≠
    values false 1 0 * values false 1 1) bad

private abbrev terminalWitness := wideTupleFactorSliceIsTerminalOfEmpty
  (ringArrows (Fin 0)) 2 2 noBlocks noPiece noOverlap noOverlapLimit
  (cone (Fin 0)) (limiting (Fin 0)) noPieceLimit noCover

example : (((terminalWitness.from stage).left ≫ (cone (Fin 0)).base) ≫
    coord Base 2 2 0) PUnit.unit = 8 := by
  rw [show (terminalWitness.from stage).left ≫ (cone (Fin 0)).base = basePoint from
    Over.w (terminalWitness.from stage), point_coord]
  decide

end HigherTupleWidePullbackFactorSliceTests
