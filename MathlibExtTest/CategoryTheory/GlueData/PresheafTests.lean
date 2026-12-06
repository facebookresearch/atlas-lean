/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import MathlibExt.CategoryTheory.GlueData.Basic
import MathlibExt.CategoryTheory.GlueData.Presheaf
import MathlibExtTest.CategoryTheory.GlueData.Examples

/-!
The proper two-chart datum is transported through the actual constant-presheaf functor.
The site has object universe 1 and arrow universe 0; values and chart indices live in universe 1.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExtTest.CategoryTheory.GlueData.Examples

namespace MathlibExtTest.CategoryTheory.GlueData.PresheafTests

attribute [local instance] uliftCategory

private abbrev Site : Type 1 := ULift.{1} (Discrete PUnit.{1})

private def probe : Siteᵒᵖ := Opposite.op (ULift.up (Discrete.mk PUnit.unit))

private abbrev D : GlueData (Siteᵒᵖ ⥤ Type 1) :=
  twoCharts.{1}.mapGlueData (Functor.const Siteᵒᵖ)

example : Mono (D.ι left) := GlueData.presheaf_ι_mono.{0} D left

example : IsPullback (D.f left right) (D.t left right ≫ D.f right left)
    (D.ι left) (D.ι right) :=
  D.presheaf_overlap_isPullback.{0} left right

example : IsPullback ((D.f left right).app probe)
    ((D.t left right ≫ D.f right left).app probe)
    ((D.ι left).app probe) ((D.ι right).app probe) :=
  (D.presheaf_overlap_isPullback.{0} left right).map ((evaluation _ _).obj probe)

example : (D.ι left).app probe ≫
    (D.gluedIso ((evaluation _ _).obj probe)).hom =
      (D.mapGlueData ((evaluation _ _).obj probe)).ι left :=
  D.ι_gluedIso_hom ((evaluation _ _).obj probe) left

example : (D.mapGlueData ((evaluation _ _).obj probe)).ι right ≫
    (D.gluedIso ((evaluation _ _).obj probe)).inv = (D.ι right).app probe :=
  D.ι_gluedIso_inv ((evaluation _ _).obj probe) right

example : Epi (Sigma.desc D.ι) := inferInstance

end MathlibExtTest.CategoryTheory.GlueData.PresheafTests
