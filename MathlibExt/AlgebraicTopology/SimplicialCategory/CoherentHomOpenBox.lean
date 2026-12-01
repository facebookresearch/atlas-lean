/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.CoherentHomBoxWords

/-!
# Anodyne path open boxes

For i ≤ j in a linear order and an interior vertex k, the path open-box inclusion is anodyne.
Consequently every map from that box to a Kan complex extends to the entire path nerve with its
restriction fixed.

## References

Emily Riehl, *Homotopy coherent structures*, arXiv:1801.07404v1 (2018), proof of Theorem II.2.7,
https://arxiv.org/pdf/1801.07404v1. The argument uses cubical-horn lifting; the positive and
negative path-face decomposition is made explicit in these modules.
-/

noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomOpenBox
open MappingCube CubeBoxes CubeBoundary

variable {J : Type u} [LinearOrder J] {i j : J}

/-- For i ≤ j and an interior vertex k, the distinguished path-open-box inclusion is anodyne. -/
theorem subcomplex_anodyne (hij : i ≤ j) (k : IntervalHom.Interior i j) :
    SSet.anodyneExtensions (subcomplex hij k).ι := by
  rw [subcomplex_eq_hornPaths hij k]
  exact MathlibExt.CategoricalSource.anodyneExtensions_hornPaths_ι k.property.1 k.property.2

open SSet.modelCategoryQuillen in
/-- For i ≤ j, every distinguished path-open-box map to a Kan complex extends to the interval path
nerve.
-/
theorem exists_fill (hij : i ≤ j) (k : IntervalHom.Interior i j) {Y : SSet.{u}} [SSet.KanComplex Y]
    (f : (subcomplex hij k : SSet) ⟶ Y) :
    ∃ g : nerve (SimplicialThickening.Path i j) ⟶ Y, (subcomplex hij k).ι ≫ g = f := by
  let _ : HasLiftingProperty (subcomplex hij k).ι (terminal.from Y) :=
    subcomplex_anodyne hij k _ (by rwa [← HomotopicalAlgebra.fibration_iff])
  let sq : CommSq f (subcomplex hij k).ι (terminal.from Y) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end CategoryTheory.CoherentRealization.HomOpenBox
