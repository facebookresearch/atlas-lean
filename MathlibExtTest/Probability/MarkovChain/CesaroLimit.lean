/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.CesaroLimit
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Cesàro limit of a stochastic matrix

* The swap chain on two states is periodic (`P ^ 2 = 1`), so its powers do not converge, yet the
  Cesàro means of its powers converge to the matrix with all entries `1 / 2`, whose rows are its
  unique stationary distribution.
* Started from state `0`, or from the signed vector `(2, -1)` of total mass `1`, the Cesàro means
  of its distributions converge to `(1 / 2, 1 / 2)`.
* Started from state `0`, the fraction of the first `n` steps spent in state `0`, the Cesàro mean
  of `(1, 0) ⬝ᵥ (v₀ ᵥ* P ^ k)`, converges to `1 / 2`.
-/

open Filter Matrix Topology MathlibExt.Probability.CesaroLimit

namespace MathlibExtTest.Probability.CesaroLimit

private def cesaroSwapChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem cesaroSwapChain_mem : cesaroSwapChain ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cesaroSwapChain]
  · fin_cases i <;> norm_num [cesaroSwapChain, Fin.sum_univ_two]

/- The swap chain fixes only the uniform distribution among the vectors of total mass `1`. -/
private theorem cesaroSwapChain_unique (w : Fin 2 → ℝ) (_ : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hw : w ᵥ* cesaroSwapChain = w) : w = ![1 / 2, 1 / 2] := by
  have h0 := congrFun hw 0
  simp [cesaroSwapChain, vecMul, dotProduct, Fin.sum_univ_two] at h0 hw1
  ext i
  fin_cases i <;> simp <;> linarith

/-- The swap chain is periodic: its square is the identity, so its powers do not converge. -/
example : cesaroSwapChain ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cesaroSwapChain, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Cesàro means of the powers of the swap chain tend to the matrix with all entries `1 / 2`. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, cesaroSwapChain ^ k) atTop
    (𝓝 (of fun _ j => (![1 / 2, 1 / 2] : Fin 2 → ℝ) j)) :=
  tendsto_inv_smul_sum_range_pow cesaroSwapChain_mem cesaroSwapChain_unique

/-- Started from state `0`, the mean distribution of the first `n` steps of the swap chain tends to
`(1 / 2, 1 / 2)`. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ![1, 0] ᵥ* cesaroSwapChain ^ k)
    atTop (𝓝 ![1 / 2, 1 / 2]) :=
  tendsto_inv_smul_sum_range_vecMul_pow cesaroSwapChain_mem cesaroSwapChain_unique
    (by norm_num [Fin.sum_univ_two])

/-- The starting vector need not be nonnegative: `(2, -1)` has total mass `1`. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ![2, -1] ᵥ* cesaroSwapChain ^ k)
    atTop (𝓝 ![1 / 2, 1 / 2]) :=
  tendsto_inv_smul_sum_range_vecMul_pow cesaroSwapChain_mem cesaroSwapChain_unique
    (by norm_num [Fin.sum_univ_two])

/-- Started from state `0`, the expected fraction of the first `n` steps spent in state `0` tends
to `1 / 2`. -/
example : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
    ![1, 0] ⬝ᵥ (![1, 0] ᵥ* cesaroSwapChain ^ k)) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_inv_mul_sum_range_dotProduct_vecMul_pow cesaroSwapChain_mem
    cesaroSwapChain_unique (v₀ := ![1, 0]) (by norm_num [Fin.sum_univ_two]) ![1, 0]
  have h12 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1 / 2, 1 / 2] = 1 / 2 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  rwa [h12] at h

end MathlibExtTest.Probability.CesaroLimit
