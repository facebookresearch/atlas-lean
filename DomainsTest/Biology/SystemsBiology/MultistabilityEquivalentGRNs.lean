/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.MultistabilityEquivalentGRNs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A coupled extension with an unstable equilibrium

The low field is `z' = z`. With one module, `x' = x`, `y' = x − y`. The static lift is `(z,z)`,
the production matrix has rows `(2,0)` and `(1,0)`, and the extra eigenvalue is `−1`.
-/

open GeneRegulatoryNetwork GeneRegulatoryNetwork.Extension Polynomial
open MetaMathlibExt (jacobianMatrix jacobianMatrix_fun_mulVec)
open scoped Matrix

private noncomputable def sample : Extension 1 1 where
  a := (!![(2 : ℝ)]).mulVec
  diff_a := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin !![(2 : ℝ)])).differentiable
  a_nonneg := by
    intro z hz i
    fin_cases i
    simpa [Matrix.mulVec, dotProduct] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz 0)
  rate := fun _ => ⟨1, zero_lt_one⟩
  B := !![1, 0]
  binary := by intro i j; fin_cases i; fin_cases j <;> simp
  U := fun _ => !![1, 0]
  G := !![1]

private theorem sampleLow : sample.low = (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := by
  funext z i
  rw [Matrix.one_mulVec]
  fin_cases i
  simp [low, sample, Matrix.mulVec, dotProduct]
  ring

private theorem sampleHigh : sample.high = (!![1, 0; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec := by
  funext x i
  fin_cases i <;>
    simp [high, production, sample, Fin.append, Fin.addCases, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

private theorem lowPoly (z : Fin 1 → ℝ) : jacobianPolynomial sample.low z = X - C 1 := by
  simp [jacobianPolynomial, sampleLow, jacobianMatrix_fun_mulVec, Matrix.charpoly_one]

private theorem highPoly (x : Fin 2 → ℝ) :
    jacobianPolynomial sample.high x = (X - C 1) * (X + C 1) := by
  simp [jacobianPolynomial, sampleHigh, jacobianMatrix_fun_mulVec, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

example : sample.IsMultistabilityEquivalent !![1, 0; 1, 0] := by
  apply equivalent_of_gain_conditions
  · intro i j; fin_cases i; fin_cases j; norm_num [sample]
  · intro i x hx t
    fin_cases i; fin_cases t
    simpa [sample, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0
  · intro z _ i
    funext t
    fin_cases i; fin_cases t
    simp [sample, lift, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.append, Fin.addCases]
  · intro z _ r
    fin_cases r
    simp [sample, lift, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.append, Fin.addCases]
  · intro u _ i j
    fin_cases i; fin_cases j <;>
      norm_num [sample, jacobianMatrix_fun_mulVec, Matrix.mul_apply, Real.sign]
  · intro r j; fin_cases r; fin_cases j <;> rfl
  · intro z _ _
    rw [lowPoly, highPoly]
    apply hasRightHalfPlaneRoucheBound_mul
    · intro z hz he
      have h : z = 1 := by simpa [sub_eq_zero] using he
      simp [h] at hz
    · intro z hz he
      have h : z = -1 := by simpa [add_eq_zero_iff_eq_neg] using he
      norm_num [h] at hz

-- Making the opposing input small never gives positivity on the entire quadrant.
example (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ¬ ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 + ε) * x - ε * K * y := by
  obtain ⟨x, y, hx, hy, he⟩ := opposingInputObstruction K ε hK hε
  intro h
  have hh := h x y hx hy
  rw [he] at hh
  norm_num at hh
