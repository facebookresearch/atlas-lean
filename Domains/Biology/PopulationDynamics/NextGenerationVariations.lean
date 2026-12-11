/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Sensitivity of the lifetime offspring matrix -/

@[expose] public section

open Filter Matrix ContinuousLinearMap
open scoped Matrix.Norms.Operator Topology

namespace PopulationGrowth

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem dFund {U : Mat n} (hu : IsUnit (1 - U)) :
    HasFDerivAt (fun X : Mat n => (1 - X)⁻¹) (mulLeftRight ℝ (Mat n) (1 - U)⁻¹ (1 - U)⁻¹) U := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at h
  convert! h.comp U ((hasFDerivAt_id U).const_sub 1) using 1
  · ext X i j
    simp [nonsing_inv_eq_ringInverse]
  · ext H i j
    change ((1 - U)⁻¹ * H * (1 - U)⁻¹) i j = -(↑hu.unit⁻¹ * (-H) * ↑hu.unit⁻¹) i j
    simp [Matrix.coe_units_inv]

/-- For any real stage-transition matrix `U` with `1 - U` invertible, the first differential
of its fundamental matrix `N = (1 - U)⁻¹` in a matrix direction `H` is `N H N`. The mixed
second differential in directions `H` and `K` is `N H N K N + N K N H N`.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (46), (48)–(54), doi:10.1111/2041-210X.12179.
The unvectorized mixed differential follows by the product rule. -/
theorem fundamental_variations (U : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit (1 - U))
    (H K : Matrix (Fin n) (Fin n) ℝ) :
    let N := (1 - U)⁻¹
    let fund := fun X : Matrix (Fin n) (Fin n) ℝ => (1 - X)⁻¹
    fderiv ℝ fund U H = N * H * N ∧ fderiv ℝ (fderiv ℝ fund) U H K =
      N * H * N * K * N + N * K * N * H * N := by
  let N := (1 - U)⁻¹
  let fund := fun X : Mat n => (1 - X)⁻¹
  change fderiv ℝ fund U H = _ ∧ fderiv ℝ (fderiv ℝ fund) U H K = _
  have d := dFund hu
  refine ⟨congrArg (fun L : Mat n →L[ℝ] Mat n => L H) d.fderiv, ?_⟩
  have reg : ContDiffAt ℝ 2 fund U := by
    have h := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit
    rw [hu.unit_spec] at h
    simpa [fund, nonsing_inv_eq_ringInverse, Function.comp_def] using
      h.comp U (contDiffAt_const.sub contDiffAt_id : ContDiffAt ℝ 2 (fun X : Mat n => 1 - X) U)
  have ee : (fun X => fderiv ℝ fund X K) =ᶠ[𝓝 U] fun X => fund X * K * fund X := by
    have hn : ∀ᶠ X : Mat n in 𝓝 U, IsUnit (1 - X) :=
      (continuous_const.sub continuous_id).continuousAt (Units.isOpen.mem_nhds hu)
    filter_upwards [hn] with X hx
    exact congrArg (fun L : Mat n →L[ℝ] Mat n => L K) (dFund hx).fderiv
  have left := (reg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt.clm_apply
    (hasFDerivAt_const K U)
  have right := (d.mul_const' K).mul' d
  have q := congrArg (fun L : Mat n →L[ℝ] Mat n => L H)
    (left.fderiv.symm.trans (ee.fderiv_eq.trans right.fderiv))
  change (fderiv ℝ fund U) 0 + fderiv ℝ (fderiv ℝ fund) U H K =
    (N * K) * (N * H * N) + ((N * H * N) * K) * N at q
  simpa only [map_zero, zero_add, mul_assoc, add_comm, N] using q

/-- Holding the survival matrix (and hence its fundamental matrix `N`) fixed, the
lifetime-offspring matrix `F N` is linear in the fertility matrix `F`: its differential is
`H N` and its mixed second differential is zero for any fertility variations `H` and `K`.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (55)–(56), doi:10.1111/2041-210X.12179. -/
theorem fertility_variations (F N H K : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ (fun X => X * N) F H = H * N ∧
      fderiv ℝ (fderiv ℝ (fun X => X * N)) F H K = 0 := by
  let L := (ContinuousLinearMap.mul ℝ (Mat n)).flip N
  change fderiv ℝ L F H = _ ∧ fderiv ℝ (fderiv ℝ L) F H K = _
  have d : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  erw [d, fderiv_const_apply]
  exact ⟨rfl, rfl⟩

end PopulationGrowth
