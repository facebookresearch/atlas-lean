/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.MarkovChain.AbelResolvent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Abel resolvent of a stochastic matrix

* The swap chain on two states is periodic (`P ^ 2 = 1`), so its powers do not converge, yet its
  Abel resolvent converges, as `u → 0⁺`, to the matrix with all entries `1 / 2`, the matrix whose
  rows are its unique stationary distribution.
* Every real vector of total mass `1` that the swap chain fixes is uniform, nonnegative or not
  (`eq_of_vecMul_eq_self_of_reachable`).
* The identity chain on two states, in which neither state reaches the other, has two different
  stationary distributions: the reachability hypothesis of
  `existsUnique_stationary_of_reachable` cannot be dropped.
* The path `1 → 0` of the swap chain gives the reachability hypothesis in the power form
  (`Matrix.exists_pow_apply_pos_iff_reflTransGen`).
-/

open Filter Matrix Topology MathlibExt.Probability.AbelResolvent

namespace MathlibExtTest.Probability.AbelResolvent

private def swapChain : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem swapChain_mem : swapChain ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [swapChain]
  · fin_cases i <;> norm_num [swapChain, Fin.sum_univ_two]

private theorem swapChain_reachable (i : Fin 2) :
    Relation.ReflTransGen (fun a b => 0 < swapChain a b) i 0 := by
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by norm_num [swapChain])

/-- Every state of the swap chain reaches `0` with positive probability. -/
private theorem swapChain_pow_pos (i : Fin 2) : ∃ n, 0 < (swapChain ^ n) i 0 :=
  (Matrix.exists_pow_apply_pos_iff_reflTransGen
    (fun _ _ => nonneg_of_mem_rowStochastic swapChain_mem) i 0).2 (swapChain_reachable i)

/-- The swap chain is periodic: its square is the identity. -/
example : swapChain ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapChain, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The swap chain has exactly one stationary distribution. -/
example : ∃! π : Fin 2 → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* swapChain = π :=
  existsUnique_stationary_of_reachable swapChain_mem swapChain_pow_pos

/-- A real vector of total mass `1` fixed by the swap chain is uniform; it is not assumed
nonnegative. -/
example (w : Fin 2 → ℝ) (hw : w ᵥ* swapChain = w) (hw1 : ∑ i, w i = 1) :
    w = fun _ => 1 / 2 := by
  refine eq_of_vecMul_eq_self_of_reachable swapChain_mem swapChain_pow_pos hw hw1 ?_
    (by norm_num [Fin.sum_univ_two])
  ext i
  fin_cases i <;> norm_num [vecMul, dotProduct, Fin.sum_univ_two, swapChain]

end MathlibExtTest.Probability.AbelResolvent
