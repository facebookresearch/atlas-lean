/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomOpenBox

/-!
# Relative lifting for path open boxes

For i ≤ j in a linear order and an interior vertex k, the anodyne path-open-box inclusion lifts
against a Kan–Quillen fibration p : X → Y. A commuting square has a diagonal extending its box
map and lying over its prescribed map on the whole path nerve. Neither X nor Y is required to be
a Kan complex.
-/

noncomputable section
universe u
open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace CategoryTheory.CoherentRealization.RelativeOpenBox

variable {J : Type u} [LinearOrder J] {i j : J}

/-- For a Kan–Quillen fibration p and a commuting open-box square, choose a diagonal extending f and
projecting to g.
-/
theorem exists_fill (hij : i ≤ j) (k : IntervalHom.Interior i j)
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    (f : (HomOpenBox.subcomplex hij k : SSet.{u}) ⟶ X)
    (g : nerve (SimplicialThickening.Path i j) ⟶ Y)
    (sq : CommSq f (HomOpenBox.subcomplex hij k).ι p g) :
    ∃ l : nerve (SimplicialThickening.Path i j) ⟶ X,
      (HomOpenBox.subcomplex hij k).ι ≫ l = f ∧ l ≫ p = g := by
  let _ : HasLiftingProperty (HomOpenBox.subcomplex hij k).ι p :=
    HomOpenBox.subcomplex_anodyne hij k p (by rwa [← fibration_iff])
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end CategoryTheory.CoherentRealization.RelativeOpenBox
