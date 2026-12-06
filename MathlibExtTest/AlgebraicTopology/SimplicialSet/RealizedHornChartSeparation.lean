/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.RealizedHornMidpoints

import Mathlib.Tactic.NormNum

/-! # The two realized interval maps of the inner two-horn are distinct -/

public section

set_option autoImplicit false

open CategoryTheory
open scoped Simplicial

namespace MathlibExtTest.RealizedHornChartSeparation

open MathlibExtTest.RealizedHornMidpoints

private theorem triangle_midpoints_ne :
    SSet.toTop.map inclusion (SSet.toTop.map SSet.horn₂₁.ι₀₁ intervalMidpoint) ≠
      SSet.toTop.map inclusion (SSet.toTop.map SSet.horn₂₁.ι₁₂ intervalMidpoint) := by
  intro same
  have coordinate : leftReadback.weights (0 : Fin 3) = rightReadback.weights (0 : Fin 3) :=
    congrArg (fun p : SSet.toTop.obj (Δ[2] : SSet.{0}) =>
      (SimplexCategory.toTopHomeo.{0} ⦋2⦌ p).weights (0 : Fin 3)) same
  have contradictory : (1 / 2 : ℝ) = 0 :=
    midpoint_coordinates.1.symm.trans (coordinate.trans midpoint_coordinates.2.2.2.1)
  norm_num at contradictory

/-- The two composites into the realized standard triangle differ at the midpoint. -/
theorem triangle_chart_maps_ne :
    SSet.toTop.map SSet.horn₂₁.ι₀₁ ≫ SSet.toTop.map inclusion ≠
      SSet.toTop.map SSet.horn₂₁.ι₁₂ ≫ SSet.toTop.map inclusion := by
  intro same
  exact triangle_midpoints_ne (ConcreteCategory.congr_hom same intervalMidpoint)

/-- In particular, the two original interval maps into the realized horn are distinct. -/
theorem horn_chart_maps_ne :
    SSet.toTop.{0}.map SSet.horn₂₁.ι₀₁ ≠ SSet.toTop.{0}.map SSet.horn₂₁.ι₁₂ := by
  intro same
  exact triangle_chart_maps_ne (congrArg
    (fun leg : SSet.toTop.obj (Δ[1] : SSet.{0}) ⟶ SSet.toTop.obj H =>
      leg ≫ SSet.toTop.map inclusion) same)

end MathlibExtTest.RealizedHornChartSeparation
