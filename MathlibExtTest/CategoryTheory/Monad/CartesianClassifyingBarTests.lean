/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.CartesianClassifyingBarNaturality
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Cartesian classifying-bar coordinates and a noninjective monoid map

The order-two group maps to the trivial monoid. Its universal-bar degree-zero map collapses
two different outer coordinates. The classifying-bar degree-one map acts on the inner monoid
coordinate, while the bundle map preserves that coordinate and removes the outer one. The
universal section inserts the actual monoid unit.
-/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Monad.ClassifyingBar Opposite
noncomputable section
set_option autoImplicit false

namespace CartesianClassifyingBarTests

private abbrev C := Multiplicative (ZMod 2)
private abbrev M : Mon (Type) := MonTypeEquivalenceMon.inverse.obj (MonCat.of C)
private abbrev N : Mon (Type) := MonTypeEquivalenceMon.inverse.obj (MonCat.of PUnit)
private abbrev f : M ⟶ N :=
  MonTypeEquivalenceMon.inverse.map (MonCat.ofHom (1 : C →* PUnit))
private def s : C := Multiplicative.ofAdd (1 : ZMod 2)
private lemma s_ne_one : s ≠ 1 := by decide

example : (universalBarSection M PUnit.unit).1 = (1 : C) := by
  rfl

example : (universalBarSection M PUnit.unit).2 = PUnit.unit := by
  rfl

example : ((classifyingBarFunctor (Type)).map f).app (op (SimplexCategory.mk 1))
    (PUnit.unit, (s, PUnit.unit)) = (PUnit.unit, (PUnit.unit, PUnit.unit)) := by
  rw [classifyingBarFunctor_map, classifyingBarMap_app_op_mk]
  rfl

example : ((universalBarFunctor (Type)).map f).app (op (SimplexCategory.mk 0))
    (s, PUnit.unit) = (PUnit.unit, PUnit.unit) := by
  rw [universalBarFunctor_map, universalBarMap_app_op_mk]
  rfl

example : ¬ Function.Injective ((universalBarMap f).app (op (SimplexCategory.mk 0))) := by
  intro h
  have he : (universalBarMap f).app (op (SimplexCategory.mk 0)) ((1 : C), PUnit.unit) =
      (universalBarMap f).app (op (SimplexCategory.mk 0)) (s, PUnit.unit) := by
    rw [universalBarMap_app_op_mk]
    rfl
  have hc : (1 : C) = s := congrArg Prod.fst (h he)
  exact s_ne_one hc.symm

example : ((universalBundleNatTrans (Type)).app M).app (op (SimplexCategory.mk 1))
    ((1 : C), (s, PUnit.unit)) = (PUnit.unit, (s, PUnit.unit)) := by
  rw [universalBundleNatTrans_app, universalBundleMap_app_op_mk]
  rfl

example : ((universalBundleNatTrans (Type)).app M).app (op (SimplexCategory.mk 1))
    (s, ((1 : C), PUnit.unit)) = (PUnit.unit, ((1 : C), PUnit.unit)) := by
  rw [universalBundleNatTrans_app, universalBundleMap_app_op_mk]
  rfl

end CartesianClassifyingBarTests
