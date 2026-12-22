/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.NormNum

/-! A map of two spans over a fixed positive-rank Weil algebra raises the rank on the
left and drops it on the right. The given pullback witness acts on both literal legs. -/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra

namespace PullbackSpanMapTests

private abbrev W (n : ℕ) := finiteSquareZero.{0} ℚ n
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat

private def pick {n : ℕ} (i : Fin n) : (Fin n → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj i

private abbrev sourceLeft : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 0)
private abbrev sourceRight : W 3 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 1)
private abbrev targetLeft : W 3 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 1)
private abbrev targetRight : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 0)
private abbrev Source := pullbackWeil sourceLeft sourceRight
private abbrev Target := pullbackWeil targetLeft targetRight

private def leftDirections : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi ![(-2 : ℚ) • LinearMap.proj 1, LinearMap.proj 0,
    (3 : ℚ) • LinearMap.proj 0 + LinearMap.proj 1]

private def rightDirections : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 2 - (3 : ℚ) • LinearMap.proj 0]

private abbrev moveLeft : W 2 ⟶ W 3 := finiteSquareZeroMap ℚ leftDirections
private abbrev moveRight : W 3 ⟶ W 2 := finiteSquareZeroMap ℚ rightDirections

private theorem leftSquare : moveLeft ≫ targetLeft = sourceLeft := by
  have h : (pick 1).comp leftDirections = pick 0 := by
    apply LinearMap.ext
    intro v
    funext i
    rfl
  rw [← finiteSquareZeroMap_comp, h]

private theorem rightSquare : moveRight ≫ targetRight = sourceRight := by
  have h : (pick 0).comp rightDirections = pick 1 := by
    apply LinearMap.ext
    intro v
    funext i
    rfl
  rw [← finiteSquareZeroMap_comp, h]

private abbrev leftLeg : Source ⟶ W 3 := pullbackFst sourceLeft sourceRight ≫ moveLeft
private abbrev rightLeg : Source ⟶ W 2 := pullbackSnd sourceLeft sourceRight ≫ moveRight

private def suppliedCone : PullbackCone targetLeft targetRight :=
  PullbackCone.mk leftLeg rightLeg (by
    change (pullbackFst sourceLeft sourceRight ≫ moveLeft) ≫ targetLeft =
      (pullbackSnd sourceLeft sourceRight ≫ moveRight) ≫ targetRight
    rw [Category.assoc, Category.assoc, leftSquare, rightSquare]
    exact pullbackCondition sourceLeft sourceRight)

private def mediator : Source ⟶ Target :=
  (pullbackConeIsLimit targetLeft targetRight).lift suppliedCone

private def point {n : ℕ} (s : ℚ) (v : Fin n → ℚ) : (W n).carrier := ULift.up ⟨s, v⟩
private abbrev sourceFirst : (W 2).carrier := point (-7) ![5, -3]
private abbrev sourceSecond : (W 3).carrier := point (-7) ![2, 5, -4]
private abbrev targetFirst : (W 3).carrier := point (-7) ![6, 5, 12]
private abbrev targetSecond : (W 2).carrier := point (-7) ![5, -10]

private def input : Source.carrier := ⟨(sourceFirst, sourceSecond), rfl⟩
private def expected : Target.carrier := ⟨(targetFirst, targetSecond), rfl⟩

example : Source.augmentation input = (-7 : ℚ) := rfl

private def readFirst (p : (W 3).carrier) : ℚ × ℚ × ℚ × ℚ :=
  ((W 3).augmentation p, p.down.snd 0, p.down.snd 1, p.down.snd 2)
private def readSecond (p : (W 2).carrier) : ℚ × ℚ × ℚ :=
  ((W 2).augmentation p, p.down.snd 0, p.down.snd 1)

private def readTarget (p : Target.carrier) : (ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) :=
  (readFirst ((F.map (pullbackFst targetLeft targetRight)).hom p),
    readSecond ((F.map (pullbackSnd targetLeft targetRight)).hom p))

private theorem firstRead :
    (readTarget ((F.map mediator).hom input)).1 = (-7, 6, 5, 12) := by
  change readFirst ((F.map moveLeft).hom sourceFirst) = _
  change let z := ((F.map (finiteSquareZeroMap ℚ leftDirections)).hom sourceFirst).down
         (z.fst, z.snd 0, z.snd 1, z.snd 2) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  change ((-7 : ℚ), (-2 : ℚ) * (-3), (5 : ℚ), (3 : ℚ) * 5 + (-3)) = _
  norm_num

private theorem secondRead :
    (readTarget ((F.map mediator).hom input)).2 = (-7, 5, -10) := by
  change readSecond ((F.map moveRight).hom sourceSecond) = _
  change let z := ((F.map (finiteSquareZeroMap ℚ rightDirections)).hom sourceSecond).down
         (z.fst, z.snd 0, z.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  change ((-7 : ℚ), 5, (-4 : ℚ) - 3 * 2) = _
  norm_num

example : readTarget ((F.map mediator).hom input) = ((-7, 6, 5, 12), (-7, 5, -10)) :=
  Prod.ext firstRead secondRead

private theorem literalRead : readTarget expected = ((-7, 6, 5, 12), (-7, 5, -10)) := rfl

example : readTarget ((F.map mediator).hom input) = readTarget expected :=
  (Prod.ext firstRead secondRead).trans literalRead.symm

end PullbackSpanMapTests
