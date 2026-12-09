/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.NormNum

/-! The equalizer of the two tangent projections retains a common nonzero direction.
The lift of a supplied fork and the inclusion of its image are read on the original carriers. -/

noncomputable section

open CategoryTheory Limits AugmentedWeilAlgebra

namespace EqualizerSurvivingTangentTests

private abbrev W (n : ℕ) := finiteSquareZero.{0} ℚ n
private abbrev F : AugmentedWeilAlgebra.{0} ℚ ⥤ CommAlgCat.{0} ℚ := forgetToCommAlgCat

private def pick (i : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj i

private abbrev first : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 0)
private abbrev second : W 2 ⟶ W 1 := finiteSquareZeroMap ℚ (pick 1)

private def doubledDiagonal : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi fun _ ↦ (2 : ℚ) • LinearMap.proj 0

private abbrev leg : W 1 ⟶ W 2 := finiteSquareZeroMap ℚ doubledDiagonal

private theorem compatible : leg ≫ first = leg ≫ second := by
  have h : (pick 0).comp doubledDiagonal = (pick 1).comp doubledDiagonal := by
    apply LinearMap.ext
    intro v
    funext i
    rfl
  rw [← finiteSquareZeroMap_comp, ← finiteSquareZeroMap_comp, h]

private def supplied : Fork first second := Fork.ofι leg compatible
private abbrev E := equalizerWeil first second
private def mediator : W 1 ⟶ E := (equalizerWeilIsLimit first second).lift supplied

private def point {n : ℕ} (a : ℚ) (v : Fin n → ℚ) : (W n).carrier := ULift.up ⟨a, v⟩
private def input : (W 1).carrier := point (-7) ![5]
private def image : E.carrier := (F.map mediator).hom input
private def excluded : (W 2).carrier := point 11 ![3, -2]

private def read (z : (W 2).carrier) : ℚ × ℚ × ℚ := (z.down.fst, z.down.snd 0, z.down.snd 1)
private def tangent (z : (W 1).carrier) : ℚ := z.down.snd 0

private theorem imageValue : image.val = (F.map leg).hom input := rfl

example : (E.augmentation image, image.val.down.snd 0) = (-7, 10) := by
  change ((image.val : (W 2).carrier).down.fst, image.val.down.snd 0) = _
  rw [imageValue]
  change let z := ((F.map (finiteSquareZeroMap ℚ doubledDiagonal)).hom input).down
         (z.fst, z.snd 0) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  change ((-7 : ℚ), (2 : ℚ) * 5) = _
  norm_num

example : read ((F.map (equalizerWeilι first second)).hom image) = (-7, 10, 10) := by
  change read image.val = _
  rw [imageValue]
  change let z := ((F.map (finiteSquareZeroMap ℚ doubledDiagonal)).hom input).down
         (z.fst, z.snd 0, z.snd 1) = _
  simp only [finiteSquareZeroMap_apply, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map]
  change ((-7 : ℚ), (2 : ℚ) * 5, (2 : ℚ) * 5) = _
  norm_num

private theorem firstRead : tangent ((F.map first).hom excluded) = 3 := by
  change (((F.map (finiteSquareZeroMap ℚ (pick 0))).hom excluded).down.snd 0 : ℚ) = 3
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  rfl

private theorem secondRead : tangent ((F.map second).hom excluded) = -2 := by
  change (((F.map (finiteSquareZeroMap ℚ (pick 1))).hom excluded).down.snd 0 : ℚ) = -2
  rw [finiteSquareZeroMap_apply, TrivSqZeroExt.snd_map]
  rfl

example : first ≠ second := by
  intro h
  have readEq := congrArg (fun k : W 2 ⟶ W 1 ↦ tangent ((F.map k).hom excluded)) h
  rw [firstRead, secondRead] at readEq
  norm_num at readEq

example : ¬ ∃ z : E.carrier, (F.map (equalizerWeilι first second)).hom z = excluded := by
  rintro ⟨z, hz⟩
  have h : (F.map first).hom z.val = (F.map second).hom z.val := z.property
  change z.val = excluded at hz
  rw [hz] at h
  have readEq := congrArg tangent h
  rw [firstRead, secondRead] at readEq
  norm_num at readEq

end EqualizerSurvivingTangentTests
