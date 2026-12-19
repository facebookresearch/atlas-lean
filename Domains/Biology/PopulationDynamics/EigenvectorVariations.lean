/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # Right and left eigenvector sensitivities in the demographic normalization -/

@[expose] public section

open Filter Matrix ContinuousLinearMap
open scoped Matrix.Norms.Elementwise Topology

namespace PopulationGrowth

variable {n : ℕ}

/-- Along any differentiable real projection-matrix curve with differentiable eigenvalue and
right and left eigenvectors, suppose the two eigenvector equations hold locally and the
normalizations are `vᵀw = 1` and `eᵀw = 1`, with `e` the all-ones column. At any parameter
`t` where the two displayed augmented matrices are invertible, the first variations of the
eigenvalue, stable stage vector and reproductive value are given by the three formulas below.
The increment `H` is the derivative of the matrix itself, not the derivative of its transpose.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (12)–(14), (21)–(22), doi:10.1111/2041-210X.12179.
The equations are evaluated on a matrix direction rather than written as column-stacked arrays. -/
theorem normalized_eigenvector_variations
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (l : ℝ → ℝ) (W V : ℝ → Fin n → ℝ) (t : ℝ)
    (hA : DifferentiableAt ℝ A t) (hl : DifferentiableAt ℝ l t)
    (hw : DifferentiableAt ℝ W t) (hv : DifferentiableAt ℝ V t)
    (her : ∀ᶠ s in 𝓝 t, A s *ᵥ W s = l s • W s)
    (hel : ∀ᶠ s in 𝓝 t, V s ᵥ* A s = l s • V s)
    (hn : ∀ᶠ s in 𝓝 t, V s ⬝ᵥ W s = 1) (he : ∀ᶠ s in 𝓝 t, (1 : Fin n → ℝ) ⬝ᵥ W s = 1)
    (hr : IsUnit (l t • 1 - A t + vecMulVec (W t) 1 * A t))
    (hs : IsUnit (l t • 1 - (A t)ᵀ + l t • vecMulVec (V t) (W t))) :
    let H := deriv A t
    let w := W t
    let v := V t
    let e : Fin n → ℝ := 1
    deriv l t = v ⬝ᵥ H *ᵥ w ∧
      deriv W t = (l t • 1 - A t + vecMulVec w e * A t)⁻¹ *ᵥ
        ((1 - vecMulVec w e) *ᵥ (H *ᵥ w)) ∧
      deriv V t = (l t • 1 - (A t)ᵀ + l t • vecMulVec v w)⁻¹ *ᵥ
        (((1 - vecMulVec v w) *ᵥ (Hᵀ *ᵥ v)) - (l t * (v ⬝ᵥ deriv W t)) • v) := by
  dsimp only
  let T := (Matrix.mulVecBilin ℝ ℝ (m := Fin n) (n := Fin n) (A := ℝ)).toContinuousBilinearMap
  let S := (dotProductBilin ℝ ℝ (m := Fin n) (A := ℝ)).toContinuousBilinearMap
  let TT := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have R := (T.hasFDerivAt.comp_hasDerivAt t hA.hasDerivAt).clm_apply hw.hasDerivAt
  have L := ((T.comp TT).hasFDerivAt.comp_hasDerivAt t hA.hasDerivAt).clm_apply hv.hasDerivAt
  have P := (S.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt).clm_apply hw.hasDerivAt
  let e : Fin n → ℝ := 1
  have M := (S e).hasFDerivAt.comp_hasDerivAt t hw.hasDerivAt
  have dr : deriv A t *ᵥ W t + A t *ᵥ deriv W t = deriv l t • W t + l t • deriv W t := by
    have er : (fun s => A s *ᵥ W s) =ᶠ[𝓝 t] fun s => l s • W s := her
    exact ((er.hasDerivAt_iff.mp R).unique (hl.hasDerivAt.smul hw.hasDerivAt)).trans (add_comm _ _)
  have hel' : (fun s => (A s)ᵀ *ᵥ V s) =ᶠ[𝓝 t] fun s => l s • V s := by
    filter_upwards [hel] with s h using (Matrix.mulVec_transpose _ _).trans h
  have dl : (deriv A t)ᵀ *ᵥ V t + (A t)ᵀ *ᵥ deriv V t = deriv l t • V t + l t • deriv V t := by
    exact ((hel'.hasDerivAt_iff.mp L).unique (hl.hasDerivAt.smul hv.hasDerivAt)).trans
      (add_comm _ _)
  have dp : deriv V t ⬝ᵥ W t + V t ⬝ᵥ deriv W t = 0 :=
    ((Filter.EventuallyEq.hasDerivAt_iff (f₀ := fun s => V s ⬝ᵥ W s)
      (f₁ := fun _ => 1) hn).mp P).unique (hasDerivAt_const t 1)
  have de : e ⬝ᵥ deriv W t = 0 := ((Filter.EventuallyEq.hasDerivAt_iff
    (f₀ := fun s => e ⬝ᵥ W s) (f₁ := fun _ => 1) he).mp M).unique (hasDerivAt_const t 1)
  have nv : V t ⬝ᵥ W t = 1 := mem_of_mem_nhds hn
  have ne : e ⬝ᵥ W t = 1 := mem_of_mem_nhds he
  have el : V t ᵥ* A t = l t • V t := mem_of_mem_nhds hel
  have dlam : deriv l t = V t ⬝ᵥ (deriv A t *ᵥ W t) := by
    have hh := congrArg (fun u => V t ⬝ᵥ u) dr
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, nv, mul_one] at hh
    rw [dotProduct_mulVec (V t) (A t), el, smul_dotProduct, smul_eq_mul] at hh
    linarith
  have op_smul (a : ℝ) (u : Fin n → ℝ) : MulOpposite.op a • u = a • u := by
    ext i
    exact mul_comm _ _
  refine ⟨dlam, ?_, ?_⟩
  · have dw := congrArg (fun u => e ⬝ᵥ u) dr
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ne, de, mul_one, mul_zero,
      add_zero] at dw
    let _ := Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hr)
    apply Eq.symm ∘ Matrix.inv_mulVec_eq_vec
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul]
    change _ - (e ⬝ᵥ _) • W t = _ - _ + (e ⬝ᵥ _) • W t
    rw [← dw, add_smul] at dr
    linear_combination (norm := abel) dr
  · let _ := Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hs)
    apply Eq.symm ∘ Matrix.inv_mulVec_eq_vec
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, op_smul]
    change _ - (W t ⬝ᵥ _) • V t - _ = _ - _ + l t • ((W t ⬝ᵥ _) • V t)
    rw [Matrix.dotProduct_transpose_mulVec, ← dlam, dotProduct_comm (W t),
      eq_neg_of_add_eq_zero_left dp, ← mul_smul, mul_neg, neg_smul]
    linear_combination (norm := abel) dl

end PopulationGrowth
