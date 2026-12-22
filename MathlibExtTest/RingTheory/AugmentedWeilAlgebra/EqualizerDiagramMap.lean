/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-! A map of parallel pairs carries the diagonal tangent of the source equalizer to a
nonzero tangent and sends the independent third direction of the same equalizer to zero. -/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra

namespace EqualizerDiagramMapTests

private abbrev W (n : ℕ) := finiteSquareZero.{0} ℚ n
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat

private def pick {n : ℕ} (i : Fin n) : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj i

private abbrev sourceFirst : W 3 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 0)
private abbrev sourceSecond : W 3 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 1)
private abbrev targetFirst : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 1)
private abbrev targetSecond : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 0)
private abbrev Source := equalizerWeil sourceFirst sourceSecond
private abbrev Target := equalizerWeil targetFirst targetSecond

private def topDirections : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi ![(-2 : ℚ) • LinearMap.proj 1, (-2 : ℚ) • LinearMap.proj 0]

private def bottomDirections : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ (-2 : ℚ) • LinearMap.proj 0

private abbrev mapTop : W 3 ⟶ W 2 := finiteSquareZeroMap ℚ topDirections
private abbrev mapBottom : W 1 ⟶ W 1 := finiteSquareZeroMap ℚ bottomDirections

private theorem firstSquare : mapTop ≫ targetFirst = sourceFirst ≫ mapBottom := by
  rw [← finiteSquareZeroMap_comp, ← finiteSquareZeroMap_comp]
  congr 1

private theorem secondSquare : mapTop ≫ targetSecond = sourceSecond ≫ mapBottom := by
  rw [← finiteSquareZeroMap_comp, ← finiteSquareZeroMap_comp]
  congr 1

private abbrev sourceInclusion : Source ⟶ W 3 := equalizerWeilι sourceFirst sourceSecond
private abbrev targetInclusion : Target ⟶ W 2 := equalizerWeilι targetFirst targetSecond

private def suppliedFork : Fork targetFirst targetSecond :=
  Fork.ofι (sourceInclusion ≫ mapTop) (by
    rw [Category.assoc, Category.assoc, firstSquare, secondSquare, ← Category.assoc,
      ← Category.assoc, equalizerWeilCondition sourceFirst sourceSecond])

private def mediator : Source ⟶ Target :=
  (equalizerWeilIsLimit targetFirst targetSecond).lift suppliedFork

private def direction (v : Fin 3 → ℚ) : (W 3).carrier := ULift.up ⟨0, v⟩
private abbrev diagonal : (W 3).carrier := direction ![-3, -3, 0]
private abbrev transverse : (W 3).carrier := direction ![0, 0, 5]

private def kept : Source.carrier := ⟨diagonal, rfl⟩
private def killed : Source.carrier := ⟨transverse, rfl⟩

private def readSource (z : Source.carrier) : ℚ × ℚ × ℚ :=
  let a := (F.map sourceInclusion).hom z
  (a.down.snd 0, a.down.snd 1, a.down.snd 2)

example : readSource kept = (-3, -3, 0) ∧ readSource killed = (0, 0, 5) := ⟨rfl, rfl⟩

example : kept ≠ 0 ∧ killed ≠ 0 := by
  constructor
  · intro h
    have h' : (-3 : ℚ) = 0 := congrArg (fun z ↦ (readSource z).1) h
    norm_num at h'
  · intro h
    have h' : (5 : ℚ) = 0 := congrArg (fun z ↦ (readSource z).2.2) h
    norm_num at h'

private def readImage (z : Source.carrier) : ℚ × ℚ × ℚ :=
  let a := (F.map targetInclusion).hom ((F.map mediator).hom z)
  (a.down.fst, a.down.snd 0, a.down.snd 1)

example : readImage kept = (0, 6, 6) := by
  change let a := ((F.map (finiteSquareZeroMap ℚ topDirections)).hom diagonal).down
         (a.fst, a.snd 0, a.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  change ((0 : ℚ), (-2 : ℚ) * (-3), (-2 : ℚ) * (-3)) = _
  norm_num

example : (F.map mediator).hom killed = 0 := by
  apply Subtype.ext
  change (F.map (finiteSquareZeroMap ℚ topDirections)).hom transverse = (0 : (W 2).carrier)
  apply ULift.ext
  refine (finiteSquareZeroMap_apply ℚ topDirections transverse).trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.fst_map _ _
  · rw [TrivSqZeroExt.snd_map]
    funext i
    fin_cases i <;> change (-2 : ℚ) * 0 = 0 <;> exact mul_zero _

end EqualizerDiagramMapTests
