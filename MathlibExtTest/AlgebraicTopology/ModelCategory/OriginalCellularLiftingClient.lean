/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.RelativeCellComplex.MonoLift
import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.RelativeCellMaps

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

universe w w' t u v

section MonoLift

variable {C : Type u} [Category.{v} C]
  {O : Type w'} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {α : O → Type t} {A B : (j : O) → α j → C}
  {cells : (j : O) → (k : α j) → A j k ⟶ B j k}
  {X Y Z T : C} {f : X ⟶ Y} (c : RelativeCellComplex.{w} cells f)
  (q : Y ⟶ T) (p : Z ⟶ T) [Mono p]
  (root : X ⟶ Z) (hroot : root ≫ p = f ≫ q)
  (lifts : (a : c.Cells) → B a.j a.i ⟶ Z)
  (hlifts : ∀ a : c.Cells, lifts a ≫ p = a.ι ≫ q)

example : ∃ lift : Y ⟶ Z, lift ≫ p = q ∧ f ≫ lift = root := by
  obtain ⟨lift, hlift⟩ := c.exists_lift_through_mono q p root hroot lifts hlifts
  refine ⟨lift, hlift, (cancel_mono p).mp ?_⟩
  rw [Category.assoc, hlift, hroot]

end MonoLift

section GeneratedCells

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) {X Y : C} (f : X ⟶ Y)

example (hf : SmallObject.relativeCellMaps.{w} d.I f) : cofibrations C f :=
  CellularLocalizationSmallness.relativeCellMaps_le_cofibrations d f hf

end GeneratedCells
