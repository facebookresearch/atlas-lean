/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexMaps
import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource

universe w u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

section OriginalSubcomplex

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f}
  (t : CellularSubcomplex c)

example (a : t.complex.Cells) (j : O) (ha : a.j < j) :
    t.originalCellAtStage a j ha ≫ t.comparison.app j ≫ c.incl.app j = (t.originalCell a).ι := by
  calc
    _ = (t.originalCell a).toStage j ha ≫ c.incl.app j :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun map => map ≫ c.incl.app j) (t.originalCellAtStage_comparison a j ha))
    _ = _ := (t.originalCell a).toStage_incl j ha

example (j : O) : t.complex.rootAtStage j ≫ t.comparison.app j ≫ c.incl.app j = f := by
  rw [← Category.assoc, t.rootAtStage_comparison, RelativeCellComplex.rootAtStage_incl]

end OriginalSubcomplex

section Effective

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ} (h : CellularSource d) {X Y : C}
  (f : X ⟶ Y) (hf : cofibrations C f)

noncomputable example : IsLimit (Fork.ofι f (pushout.condition (f := f) (g := f))) :=
  EffectiveCofibrations.originalPushoutEqualizer h.effectiveCofibrations f hf

example (s : Fork (pushout.inl f f) (pushout.inr f f)) :
    (h.originalPushoutEqualizer f hf).lift s ≫ f = s.ι :=
  Fork.IsLimit.lift_ι (h.originalPushoutEqualizer f hf)

end Effective
