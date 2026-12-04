/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import MathlibExt.Analysis.Calculus.Wronskian

@[expose] public section

namespace MathlibExtTest.Analysis.Calculus.Wronskian

open MetaMathlibExt

-- The empty family and a single function.
example (z : ℂ) : wronskian (![] : Fin 0 → ℂ → ℂ) z = 1 := wronskian_fin_zero _ z

example (z : ℂ) : wronskian ![Complex.exp] z = Complex.exp z := wronskian_fin_one _ z

-- A concrete `2 × 2` Wronskian: `W(1, z) = 1`.
example (z : ℂ) : wronskian ![fun _ => (1 : ℂ), fun y => y] z = 1 := by
  simp [wronskian, Matrix.det_fin_two]

-- Computed values: `W(z, z²) = z²`.
example (z : ℂ) : wronskian ![fun y => y, fun y => y ^ 2] z = z ^ 2 := by
  simp [wronskian, Matrix.det_fin_two, iteratedDeriv_one]
  ring

-- A direct check of the change of variable with `T w = a * w`: `W(c ∘ T) = a · W(c) ∘ T`.
example (c : Fin 2 → ℂ → ℂ) (hc : ∀ j, ContDiff ℂ 1 (c j)) (a w : ℂ) :
    wronskian (fun j => c j ∘ (a * ·)) w = a * wronskian c (a * w) := by
  rw [wronskian_comp c (a * ·) (by fun_prop) fun j => (hc j).contDiffAt]
  simp

-- A linearly dependent family has vanishing Wronskian.
example (f : ℂ → ℂ) (hf : ContDiff ℂ 1 f) (z : ℂ) :
    wronskian ![f, fun y => 2 * f y] z = 0 := by
  refine wronskian_eq_zero_of_not_linearIndependent
    (fun i => by fin_cases i <;> simp [hf.contDiffAt, contDiffAt_const.mul hf.contDiffAt]) ?_
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![2, -1], ?_, 0, by simp⟩
  ext y
  simp [Fin.sum_univ_two]

-- Holomorphic functions on an open set: the change-of-variable law and the common factor law.
example {U : Set ℂ} (hU : IsOpen U) (c : Fin 3 → ℂ → ℂ) (hc : ∀ j, DifferentiableOn ℂ (c j) U)
    (T : ℂ → ℂ) (hT : Differentiable ℂ T) (w : ℂ) (hw : T w ∈ U) :
    wronskian (fun j y => deriv T y * c j (T y)) w = deriv T w ^ 6 * wronskian c (T w) :=
  wronskian_deriv_mul_comp c T (hT.contDiff.contDiffAt) fun j =>
    ((hc j).contDiffOn hU).contDiffAt (hU.mem_nhds hw)

example {U : Set ℂ} (hU : IsOpen U) (u : ℂ → ℂ) (f : Fin 2 → ℂ → ℂ)
    (hu : DifferentiableOn ℂ u U) (hf : ∀ j, DifferentiableOn ℂ (f j) U) {z : ℂ} (hz : z ∈ U) :
    wronskian (fun j y => u y * f j y) z = u z ^ 2 * wronskian f z :=
  wronskian_mul_left u f ((hu.contDiffOn hU).contDiffAt (hU.mem_nhds hz))
    fun j => ((hf j).contDiffOn hU).contDiffAt (hU.mem_nhds hz)

-- Composition with a translation leaves the Wronskian unchanged (`T' = 1`).
example (c : Fin 2 → ℂ → ℂ) (hc : ∀ j, ContDiff ℂ 1 (c j)) (a w : ℂ) :
    wronskian (fun j => c j ∘ (· + a)) w = wronskian c (w + a) := by
  rw [wronskian_comp c (· + a) (by fun_prop) fun j => (hc j).contDiffAt]
  simp

-- A change of basis multiplies the Wronskian by the determinant.
example (f : Fin 2 → ℂ → ℂ) (hf : ∀ i, ContDiff ℂ 1 (f i)) (z : ℂ) :
    wronskian (fun j y => ∑ i, !![1, 1; 0, 1] i j * f i y) z = wronskian f z := by
  rw [wronskian_sum_mul f _ fun i => (hf i).contDiffAt]
  simp [Matrix.det_fin_two]

end MathlibExtTest.Analysis.Calculus.Wronskian
