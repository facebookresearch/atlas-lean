/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra
open HomotopicalAlgebra.EffectiveCellularSubcomplexExtension
open HomotopicalAlgebra.EffectiveCellularSubcomplexContainment

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (h : EffectiveCofibrations C)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (t u : CellularSubcomplex c) (H : SupportLE d c t u)

example : containmentMap d c t u h H ≫ u.inclusion = t.inclusion :=
  containmentMap_ambient d c t u h H

example (j : O) :
    t.complex.incl.app j ≫ containmentMap d c t u h H =
      (comparison d c t u h H).app j ≫ u.complex.incl.app j :=
  comparison_endpoint d c t u h H j

example (j : O) : (prefixComplex d c j).isoBot = c.isoBot :=
  prefixComplex_isoBot d c j

example : (asSubcomplex d c t u h H).complex = t.complex :=
  asSubcomplex_complex d c t u h H
