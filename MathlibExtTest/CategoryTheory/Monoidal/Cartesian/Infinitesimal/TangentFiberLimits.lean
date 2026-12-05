/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiberLimits

/-! Consumer tests for the chosen fiber limit with stage maps on both components. -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed PointedTangent

universe w' w v u

namespace PointedTangentFiberLimitTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)
  {J : Type w} [Category.{w'} J] (F : J ⥤ Arrow C)
  [∀ j : J, HasPullback ((projection zero).app (F.obj j).right) (F.obj j).hom]
  (c : Cone F) [HasPullback ((projection zero).app c.pt.right) c.pt.hom]
  (hs : IsLimit (Arrow.leftFunc.mapCone c)) (hm : IsLimit (Arrow.rightFunc.mapCone c))
  [HasLimit (fiberDiagram zero F)]

example (j : J) : (fiberLimitIso zero F c hs hm).hom ≫ limit.π _ j ≫
    (fiberDiagramPath zero F).app j =
      fiberPath zero c.pt.hom ≫ (ihom D).map (c.π.app j).right := by
  rw [fiberLimitIso_hom_π_assoc]
  exact fiberMap_path zero (x := c.pt.hom) (y := (F.obj j).hom)
    (c.π.app j).left (c.π.app j).right (Arrow.w (c.π.app j)).symm

example (j : J) : (fiberLimitIso zero F c hs hm).hom ≫ limit.π _ j ≫
    (fiberDiagramBase zero F).app j = fiberBase zero c.pt.hom ≫ (c.π.app j).left := by
  rw [fiberLimitIso_hom_π_assoc]
  exact fiberMap_base zero (x := c.pt.hom) (y := (F.obj j).hom)
    (c.π.app j).left (c.π.app j).right (Arrow.w (c.π.app j)).symm

example (j : J) : (fiberLimitIso zero F c hs hm).inv ≫ (fiberLimitCone zero F c).π.app j =
    limit.π _ j := fiberLimitIso_inv_π zero hs hm j

section Naturality

variable {G : J ⥤ Arrow C}
  [∀ j : J, HasPullback ((projection zero).app (G.obj j).right) (G.obj j).hom]
  (e : Cone G) [HasPullback ((projection zero).app e.pt.right) e.pt.hom]
  (ht : IsLimit (Arrow.leftFunc.mapCone e)) (hn : IsLimit (Arrow.rightFunc.mapCone e))
  [HasLimit (fiberDiagram zero G)]

example (τ : F ⟶ G) (a : c.pt ⟶ e.pt)
    (h : ∀ j, a ≫ e.π.app j = c.π.app j ≫ τ.app j) :
    limMap (fiberDiagramMap zero τ) ≫ (fiberLimitIso zero G e ht hn).inv =
      (fiberLimitIso zero F c hs hm).inv ≫ fiberSquareMap zero a :=
  fiberLimitIso_inv_natural zero hs hm ht hn τ a h

end Naturality

end PointedTangentFiberLimitTest
