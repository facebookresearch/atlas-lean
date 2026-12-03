/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.DarcyLawHydraulicHead
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum

open Matrix WantedExt.Physics

private abbrev Point := EuclideanSpace ℝ (Fin 3)

private def pressure (y : Point) : ℝ := 2 * y 0 + 3 * y 2

private lemma pressure_hasGradientAt (x : Point) :
    HasGradientAt pressure (EuclideanSpace.single 0 2 + EuclideanSpace.single 2 3) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := InnerProductSpace.toDual ℝ Point (EuclideanSpace.single 0 2 + EuclideanSpace.single 2 3)
  have hL : (L : Point → ℝ) = pressure := by
    funext y
    change (InnerProductSpace.toDual ℝ Point
      (EuclideanSpace.single 0 2 + EuclideanSpace.single 2 3)) y = pressure y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, pressure]
  exact hL ▸ L.hasFDerivAt

-- Gravity and the upward pressure gradient add in coordinate 2. The head form must give
-- the same nonzero flux, with zero middle component and strictly negative dissipation.
example (x : Point) :
    let K : Matrix (Fin 3) (Fin 3) ℝ := (5 : ℝ) • 1
    let v := gradient pressure x + (2 * 3 : ℝ) • EuclideanSpace.single 2 1
    let q := -(1 / 4 : ℝ) • toEuclideanLin K v
    q = EuclideanSpace.single 0 (-(5 / 2)) + EuclideanSpace.single 2 (-(45 / 4)) ∧
      q = -(15 / 2 : ℝ) • gradient (fun y => pressure y / (2 * 3) + y 2) x ∧
      inner ℝ q v = -(425 / 4 : ℝ) := by
  intro K v q
  have hK : K.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 5)
  have hLaw := darcy_law_hydraulic_head (ρ := 2) (μ := 4) (g := 3)
    (by norm_num) (by norm_num) (by norm_num) K hK pressure
    (fun y => (pressure_hasGradientAt y).differentiableAt)
  have hv : v = EuclideanSpace.single 0 2 + EuclideanSpace.single 2 9 := by
    dsimp [v]
    rw [(pressure_hasGradientAt x).gradient, add_assoc]
    congr 1
    apply PiLp.ext
    intro i
    by_cases hi : i = 2 <;> norm_num [PiLp.add_apply, PiLp.smul_apply, hi]
  have hq : q = EuclideanSpace.single 0 (-(5 / 2)) + EuclideanSpace.single 2 (-(45 / 4)) := by
    change -(1 / 4 : ℝ) • toLpLin 2 2 ((5 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v = _
    rw [map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hv]
    apply PiLp.ext
    intro i
    by_cases h0 : i = 0 <;> by_cases h2 : i = 2 <;>
      norm_num [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, h0, h2] at *
  refine ⟨hq, ?_, ?_⟩
  · have hconductivity : (5 * 2 * 3 / 4 : ℝ) = 15 / 2 := by norm_num
    simpa only [hconductivity] using hLaw.2 5 (by norm_num) rfl x
  · rw [hq, hv]
    norm_num [inner_add_left, EuclideanSpace.inner_single_left, PiLp.add_apply, PiLp.single_apply]

-- This nonzero diagonal permeability vanishes in the vertical direction, so gravity has
-- nonzero driving force but produces neither flux nor dissipation.
example (x : Point) :
    let K : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i => if i = 2 then 0 else 1
    let p : Point → ℝ := fun _ => 7
    let v := gradient p x + (2 * 3 : ℝ) • EuclideanSpace.single 2 1
    let q := -(1 / 4 : ℝ) • toEuclideanLin K v
    v ≠ 0 ∧ q = 0 ∧ inner ℝ q v = 0 := by
  intro K p v q
  have hK : K.PosSemidef := Matrix.PosSemidef.diagonal fun i => by split <;> norm_num
  have hLaw := darcy_law_hydraulic_head (ρ := 2) (μ := 4) (g := 3)
    (by norm_num) (by norm_num) (by norm_num) K hK p (differentiable_const _)
  have hv : v = EuclideanSpace.single 2 6 := by
    change gradient (fun _ : Point => (7 : ℝ)) x + (2 * 3 : ℝ) • EuclideanSpace.single 2 1 = _
    rw [gradient_fun_const, zero_add]
    apply PiLp.ext
    intro i
    by_cases hi : i = 2 <;> norm_num [PiLp.smul_apply, PiLp.single_apply, hi]
  have hq : q = 0 := by
    change -(1 / 4 : ℝ) • toLpLin 2 2 K v = 0
    rw [hv, toLpLin_apply, PiLp.ofLp_single, show K = _ from rfl, diagonal_mulVec_single]
    simp
  refine ⟨by rw [hv]; norm_num, hq, le_antisymm (hLaw.1 x) ?_⟩
  rw [hq, inner_zero_left]
