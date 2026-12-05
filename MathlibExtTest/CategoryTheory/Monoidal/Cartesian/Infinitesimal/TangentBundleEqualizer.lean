/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentBundleEqualizer
public import MathlibExt.CategoryTheory.Monoidal.Closed.GlobalElements

/-! Consumer tests for the slice equalizer of two different maps in `Type`. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed PointedTangent

namespace PointedTangentBundleEqualizerTest

noncomputable section

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false
private def parity : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 2 == 1
private def constFalse : (ℕ : Type) ⟶ Bool := ↾fun _ ↦ false
private abbrev evenIncl := equalizer.ι parity constFalse

private def evenPath : (Bool : Type) ⟶ equalizer parity constFalse :=
  equalizer.lift (↾fun d : Bool ↦ if d then 8 else 2) (by
    ext d
    cases d <;> rfl)

private def pathPoint : 𝟙_ (Type) ⟶ (bundle atFalse (equalizer parity constFalse)).left :=
  curry' evenPath

example : uncurry' (pathPoint ≫
    ((bundleEqualizerIso atFalse parity constFalse).hom ≫ equalizer.ι _ _).left ≫
      fiberPath atFalse evenIncl) true = (8 : ℕ) := by
  rw [bundleEqualizerIso_hom_ι, bundleEqualizerInclusion_path]
  change uncurry' (curry' evenPath ≫ (ihom (Bool : Type)).map evenIncl) true = _
  rw [uncurry'_map, uncurry'_curry', evenPath, equalizer.lift_ι]
  rfl

example : (bundleEqualizerIso atFalse parity constFalse).inv ≫
    bundleEqualizerInclusion atFalse parity constFalse = equalizer.ι _ _ :=
  bundleEqualizerIso_inv_ι atFalse parity constFalse

example : (bundleEqualizerInclusion atFalse parity constFalse).left ≫ fiberBase atFalse evenIncl =
    (projection atFalse).app (equalizer parity constFalse) :=
  bundleEqualizerInclusion_base atFalse parity constFalse

end

end PointedTangentBundleEqualizerTest
