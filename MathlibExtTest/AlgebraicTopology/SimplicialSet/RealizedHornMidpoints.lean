/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

import Mathlib.Tactic.NormNum

/-! # Barycentric midpoints along the two realized legs of the inner two-horn -/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Convexity
open scoped Simplicial

namespace MathlibExtTest.RealizedHornMidpoints

abbrev H : SSet.{0} := SSet.horn.{0} 2 (1 : Fin 3)

abbrev inclusion : H ⟶ (Δ[2] : SSet.{0}) := (SSet.horn.{0} 2 (1 : Fin 3)).ι

/-- The standard-simplex point with half of its weight on each specified vertex. -/
noncomputable def midpointOn {size : ℕ} (first second : Fin size) : StdSimplex ℝ (Fin size) :=
  StdSimplex.duple (s := (1 / 2 : ℝ)) (t := (1 / 2 : ℝ)) first second
    (by norm_num) (by norm_num) (by norm_num)

/-- The same realized interval midpoint is used for both horn legs. -/
noncomputable def intervalMidpoint : SSet.toTop.obj (Δ[1] : SSet.{0}) :=
  (SimplexCategory.toTopHomeo.{0} ⦋1⦌).symm (midpointOn (0 : Fin 2) 1)

/-- The left chart midpoint, evaluated through the actual realized horn inclusion. -/
noncomputable def leftReadback : StdSimplex ℝ (Fin 3) :=
  SimplexCategory.toTopHomeo.{0} ⦋2⦌
    (SSet.toTop.map inclusion (SSet.toTop.map SSet.horn₂₁.ι₀₁ intervalMidpoint))

/-- The right chart midpoint, evaluated through the actual realized horn inclusion. -/
noncomputable def rightReadback : StdSimplex ℝ (Fin 3) :=
  SimplexCategory.toTopHomeo.{0} ⦋2⦌
    (SSet.toTop.map inclusion (SSet.toTop.map SSet.horn₂₁.ι₁₂ intervalMidpoint))

private theorem read_coface (missing : Fin 3) :
    SimplexCategory.toTopHomeo.{0} ⦋2⦌
        (SSet.toTop.map (SSet.stdSimplex.δ missing) intervalMidpoint) =
      midpointOn (missing.succAbove (0 : Fin 2)) (missing.succAbove (1 : Fin 2)) := by
  have coface_map :
      (SSet.stdSimplex.δ (n := 1) missing : (Δ[1] : SSet.{0}) ⟶ Δ[2]) =
        SSet.stdSimplex.map (SimplexCategory.δ (n := 1) missing) := rfl
  rw [coface_map]
  have naturality := SimplexCategory.toTopHomeo_naturality_apply.{0}
    (SimplexCategory.δ (n := 1) missing) intervalMidpoint
  simpa only [intervalMidpoint, Homeomorph.apply_symm_apply, midpointOn,
    StdSimplex.map_duple, SimplexCategory.δ_apply] using naturality

private theorem read_horn_leg (leg : (Δ[1] : SSet.{0}) ⟶ H) (missing : Fin 3)
    (fac : leg ≫ inclusion = SSet.stdSimplex.δ missing) :
    SimplexCategory.toTopHomeo.{0} ⦋2⦌
        (SSet.toTop.map inclusion (SSet.toTop.map leg intervalMidpoint)) =
      midpointOn (missing.succAbove (0 : Fin 2)) (missing.succAbove (1 : Fin 2)) := by
  have mapped : SSet.toTop.map leg ≫ SSet.toTop.map inclusion =
      SSet.toTop.map (SSet.stdSimplex.δ missing) :=
    (SSet.toTop.map_comp leg inclusion).symm.trans (congrArg SSet.toTop.map fac)
  have evaluated := ConcreteCategory.congr_hom mapped intervalMidpoint
  exact (congrArg (fun p : SSet.toTop.obj (Δ[2] : SSet.{0}) =>
    SimplexCategory.toTopHomeo.{0} ⦋2⦌ p) evaluated).trans (read_coface missing)

/-- The original left leg omits vertex `2`. -/
theorem left_midpoint : leftReadback = midpointOn (0 : Fin 3) 1 := by
  have firstVertex : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
  have secondVertex : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
  exact (read_horn_leg SSet.horn₂₁.ι₀₁ 2 (SSet.horn.ι_ι 1 2 (by decide))).trans
    (congrArg₂ midpointOn firstVertex secondVertex)

/-- The original right leg omits vertex `0`. -/
theorem right_midpoint : rightReadback = midpointOn (1 : Fin 3) 2 := by
  have firstVertex : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have secondVertex : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  exact (read_horn_leg SSet.horn₂₁.ι₁₂ 0 (SSet.horn.ι_ι 1 0 (by decide))).trans
    (congrArg₂ midpointOn firstVertex secondVertex)

/-- The six barycentric coordinates of the two midpoint images. -/
theorem midpoint_coordinates :
    leftReadback.weights 0 = 1 / 2 ∧ leftReadback.weights 1 = 1 / 2 ∧
    leftReadback.weights 2 = 0 ∧ rightReadback.weights 0 = 0 ∧
    rightReadback.weights 1 = 1 / 2 ∧ rightReadback.weights 2 = 1 / 2 := by
  rw [left_midpoint, right_midpoint]
  simp (config := { decide := true }) [midpointOn, StdSimplex.weights_duple]

end MathlibExtTest.RealizedHornMidpoints
