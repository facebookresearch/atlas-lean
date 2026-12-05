/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexExtension

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.EffectiveCellularSubcomplexExtension

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (h : EffectiveCofibrations C)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f) (t : CellularSubcomplex c)

example : cofibrations C t.inclusion := inclusionCofibration d c h t

example (s : Fork (pushout.inl t.inclusion t.inclusion) (pushout.inr t.inclusion t.inclusion)) :
    (inclusionPushoutEqualizer d c h t).lift s ≫ t.inclusion = s.ι :=
  Fork.IsLimit.lift_ι (inclusionPushoutEqualizer d c h t)
