/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentBundleEqualizer
import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentBundleEqualizer

/-! The two paths over the equalizer of distinct nonconstant maps have different base
values. The inverse comparison starts from a separately supplied slice point. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed PointedTangent

namespace PointedTangentBundleEqualizerTwoMapsTest

private abbrev U := 𝟙_ Type
private abbrev H : Type ⥤ Type := ihom (Bool : Type)
private def zeroPoint : U ⟶ Bool := ↾fun _ ↦ false
private def f : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 4 == 1
private def g : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 4 == 3
private abbrev E := equalizer f g
private abbrev i : E ⟶ ℕ := equalizer.ι f g
private abbrev L := bundleEqualizerLeft zeroPoint f g
private abbrev R := bundleEqualizerRight zeroPoint f g
private abbrev comparison := bundleEqualizerIso zeroPoint f g
private abbrev bundleE := bundle zeroPoint E
private abbrev pathLeg := fiberPath zeroPoint i
private abbrev baseLeg := fiberBase zeroPoint i
private abbrev targetPath := fiberPath zeroPoint (i ≫ f)

example : f 1 = true ∧ g 1 = false ∧ f 3 = false ∧ g 3 = true := by decide

private def forwardRaw : Bool ⟶ ℕ := ↾fun d ↦ if d then 8 else 2
private theorem forward_agrees : forwardRaw ≫ f = forwardRaw ≫ g := by
  apply ConcreteCategory.hom_ext
  intro d
  cases d <;> rfl

private def forwardPoint : U ⟶ bundleE.left := curry' (equalizer.lift forwardRaw forward_agrees)
private abbrev forwardLeg := comparison.hom ≫ equalizer.ι L R

private theorem forward_leg : forwardLeg = bundleEqualizerInclusion zeroPoint f g := by
  change limit.lift (parallelPair L R) (bundleEqualizerFork zeroPoint f g) ≫
    limit.π (parallelPair L R) WalkingParallelPair.zero =
      (bundleEqualizerFork zeroPoint f g).π.app WalkingParallelPair.zero
  exact limit.lift_π _ _

private theorem forward_path : forwardLeg.left ≫ pathLeg = H.map i := by
  rw [forward_leg]
  exact pullback.lift_fst _ _ _

private theorem forward_base : forwardLeg.left ≫ baseLeg = (projection zeroPoint).app E :=
  Over.w forwardLeg

example : uncurry' (forwardPoint ≫ forwardLeg.left ≫ pathLeg) false = 2 ∧
    uncurry' (forwardPoint ≫ forwardLeg.left ≫ pathLeg) true = 8 := by
  rw [forward_path]
  change uncurry' (curry' (equalizer.lift forwardRaw forward_agrees) ≫ (ihom (Bool : Type)).map i)
    false = 2 ∧ uncurry' (curry' (equalizer.lift forwardRaw forward_agrees) ≫
      (ihom (Bool : Type)).map i) true = 8
  rw [uncurry'_map, uncurry'_curry', equalizer.lift_ι]
  exact ⟨rfl, rfl⟩

example : (forwardPoint ≫ forwardLeg.left ≫ baseLeg ≫ i) PUnit.unit = 2 := by
  rw [reassoc_of% forward_base]
  change i (equalizer.lift forwardRaw forward_agrees false) = _
  exact ConcreteCategory.congr_hom (equalizer.lift_ι forwardRaw forward_agrees) false

private def inverseRaw : Bool ⟶ ℕ := ↾fun d ↦ if d then 12 else 4
private theorem inverse_agrees : inverseRaw ≫ f = inverseRaw ≫ g := by
  apply ConcreteCategory.hom_ext
  intro d
  cases d <;> rfl

private def atFour : U ⟶ ℕ := ↾fun _ ↦ 4
private theorem atFour_agrees : atFour ≫ f = atFour ≫ g := by
  apply ConcreteCategory.hom_ext
  intro p
  change f 4 = g 4
  decide
private def basePoint : U ⟶ E := equalizer.lift atFour atFour_agrees
private abbrev inputOver := Over.mk basePoint

private theorem inverse_compatible :
    curry' inverseRaw ≫ (projection zeroPoint).app ℕ = basePoint ≫ i := by
  rw [basePoint, equalizer.lift_ι]
  rfl

private def independent : inputOver ⟶ restrictedBundle zeroPoint i :=
  Over.homMk (pullback.lift (curry' inverseRaw) basePoint inverse_compatible)
    (pullback.lift_snd _ _ _)

private theorem independent_path : independent.left ≫ pathLeg = curry' inverseRaw :=
  pullback.lift_fst _ _ _

private theorem independent_agrees : independent ≫ L = independent ≫ R := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (independent.left ≫ L.left) ≫ targetPath = (independent.left ≫ R.left) ≫ targetPath
    have hl : L.left ≫ targetPath = pathLeg ≫ H.map f := restrictedBundleMap_path zeroPoint f _
    have hr : R.left ≫ targetPath = pathLeg ≫ H.map g := restrictedBundleMap_path zeroPoint g _
    rw [Category.assoc, Category.assoc, hl, hr, reassoc_of% independent_path,
      reassoc_of% independent_path]
    apply uncurry'_injective
    rw [uncurry'_map, uncurry'_map, uncurry'_curry']
    exact inverse_agrees
  · exact (Over.w (independent ≫ L)).trans (Over.w (independent ≫ R)).symm

private def inverseInput : inputOver ⟶ equalizer L R :=
  equalizer.lift independent independent_agrees

private def forkPath (s : Fork L R) : s.pt.left ⟶ H.obj ℕ := s.ι.left ≫ pathLeg

private theorem forkPath_agrees (s : Fork L R) :
    forkPath s ≫ H.map f = forkPath s ≫ H.map g := by
  have eq := congrArg (fun m ↦ m.left ≫ targetPath) s.condition
  simpa only [Over.comp_left, Category.assoc, L, R, bundleEqualizerLeft, bundleEqualizerRight,
    restrictedBundleMap_path, forkPath] using eq

private abbrev mappedLimit := isLimitOfHasEqualizerOfPreservesLimit H f g

private theorem inverse_path_leg :
    comparison.inv.left ≫ H.map i = (equalizer.ι L R).left ≫ pathLeg := by
  let s : Fork L R := limit.cone (parallelPair L R)
  change mappedLimit.lift (Fork.ofι (forkPath s) (forkPath_agrees s)) ≫ H.map i =
    forkPath s
  exact Fork.IsLimit.lift_ι mappedLimit

private abbrev inverseOutput : U ⟶ H.obj E := (inverseInput ≫ comparison.inv).left

private theorem inverse_path : inverseOutput ≫ H.map i = curry' inverseRaw := by
  let inv : (equalizer L R).left ⟶ H.obj E := comparison.inv.left
  have hl : inv ≫ H.map i = (equalizer.ι L R).left ≫ pathLeg := inverse_path_leg
  calc
    _ = inverseInput.left ≫ (inv ≫ H.map i) := Category.assoc _ _ _
    _ = (inverseInput ≫ equalizer.ι L R).left ≫ pathLeg :=
      (congrArg (fun k ↦ inverseInput.left ≫ k) hl).trans (Category.assoc _ _ _).symm
    _ = independent.left ≫ pathLeg := by
      exact congrArg (fun m : inputOver ⟶ restrictedBundle zeroPoint i ↦ m.left ≫ pathLeg)
        (equalizer.lift_ι independent independent_agrees)
    _ = _ := independent_path

example : uncurry' (inverseOutput ≫ H.map i) false = 4 ∧
    uncurry' (inverseOutput ≫ H.map i) true = 12 := by
  rw [inverse_path, uncurry'_curry']
  exact ⟨rfl, rfl⟩

example : (inverseOutput ≫ (projection zeroPoint).app E ≫ i) PUnit.unit = 4 := by
  have h : inverseOutput ≫ (projection zeroPoint).app E = basePoint :=
    Over.w (inverseInput ≫ comparison.inv)
  have readback : inverseOutput ≫ (projection zeroPoint).app E ≫ i = atFour :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k : U ⟶ E ↦ k ≫ i) h).trans (equalizer.lift_ι atFour atFour_agrees))
  exact ConcreteCategory.congr_hom readback PUnit.unit

end PointedTangentBundleEqualizerTwoMapsTest
