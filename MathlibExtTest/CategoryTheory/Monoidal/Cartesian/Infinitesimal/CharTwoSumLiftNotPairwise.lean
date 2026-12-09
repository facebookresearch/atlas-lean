/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherInfinitesimals
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.DualNumber

/-! In characteristic two, two first-order points can have a first-order sum without
coming from a point of the original pairwise locus. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CommRingObj RingObj

namespace CharTwoSumLiftNotPairwiseTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 2
private abbrev E := DualNumber K
private abbrev R := DualNumber E
private abbrev D := firstOrderInfinitesimals R
private abbrev D₂ := pairwiseInfinitesimals R 2
private abbrev T := 𝟙_ Type

private def x : R := ⟨⟨0, 1⟩, ⟨0, 1⟩⟩
private def y : R := ⟨⟨0, 0⟩, ⟨1, 1⟩⟩

private theorem x_sq : x * x = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> rfl

private theorem y_sq : y * y = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> rfl

private theorem sum_sq : (x + y) * (x + y) = 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> rfl

private theorem mixed_coefficient : (x * y).snd.snd = (1 : K) := rfl

private def diskPoint (a : R) (h : a * a = 0) : T ⟶ D :=
  firstOrderInfinitesimals.lift (↾fun _ ↦ a) (ConcreteCategory.ext_apply fun _ ↦ h)

private abbrev leftPoint := diskPoint x x_sq
private abbrev rightPoint := diskPoint y y_sq
private abbrev read (p : T ⟶ D) := p ≫ firstOrderInfinitesimals.ι R

private theorem read_diskPoint (a : R) (h : a * a = 0) : read (diskPoint a h) = (↾fun _ ↦ a) :=
  firstOrderInfinitesimals.lift_ι _ _

private def sumPoint : T ⟶ D := firstOrderInfinitesimals.lift (read leftPoint + read rightPoint)
  (by
    rw [read_diskPoint, read_diskPoint]
    exact ConcreteCategory.ext_apply fun _ ↦ sum_sq)

private theorem read_sum : read sumPoint = read leftPoint + read rightPoint :=
  firstOrderInfinitesimals.lift_ι _ _

example : ((read sumPoint) PUnit.unit).fst.snd = (1 : K) ∧
    ((read sumPoint) PUnit.unit).snd.fst = (1 : K) ∧
    ((read sumPoint) PUnit.unit).snd.snd = (0 : K) := by
  rw [read_sum, read_diskPoint, read_diskPoint]
  exact ⟨rfl, rfl, rfl⟩

example : ((read leftPoint) PUnit.unit * (read rightPoint) PUnit.unit).snd.snd = (1 : K) := by
  rw [read_diskPoint, read_diskPoint]
  exact mixed_coefficient

example : ¬ ∃ p : T ⟶ D₂,
    p ≫ higherInfinitesimalsTuple.coord R 1 2 0 = read leftPoint ∧
    p ≫ higherInfinitesimalsTuple.coord R 1 2 1 = read rightPoint := by
  rintro ⟨p, hleft, hright⟩
  have hp := higherInfinitesimalsTuple.prod_coord R 1 2 p ![0, 1]
  rw [Fin.prod_univ_two] at hp
  change (p ≫ higherInfinitesimalsTuple.coord R 1 2 0) *
    (p ≫ higherInfinitesimalsTuple.coord R 1 2 1) = 0 at hp
  rw [hleft, hright, read_diskPoint, read_diskPoint] at hp
  have hzero : x * y = 0 := ConcreteCategory.congr_hom hp PUnit.unit
  have hmix : (0 : K) = 1 := (congrArg (fun a : R ↦ a.snd.snd) hzero).symm.trans mixed_coefficient
  exact (by decide : (0 : K) ≠ 1) hmix

end CharTwoSumLiftNotPairwiseTests
