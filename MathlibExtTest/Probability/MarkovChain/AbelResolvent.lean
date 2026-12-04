/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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
* `Matrix.exists_pow_apply_pos_iff_reflTransGen` both ways: the path `1 → 0` of the swap chain
  gives a positive power, and in the chain `!![1/2, 1/2; 0, 1]`, where state `1` is absorbing, no
  power has a positive `(1, 0)` entry.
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

private noncomputable def absorbedChain : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 0, 1]

/-- In `absorbedChain` state `1` is absorbing: no power has a positive `(1, 0)` entry. -/
example : ¬ ∃ n, 0 < (absorbedChain ^ n) 1 0 := by
  rw [Matrix.exists_pow_apply_pos_iff_reflTransGen (fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [absorbedChain])]
  intro h
  have key : ∀ b, Relation.ReflTransGen (fun a b => 0 < absorbedChain a b) 1 b → b = 1 := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      fin_cases c
      · norm_num [absorbedChain] at hbc
      · rfl
  exact absurd (key 0 h) (by decide)

/-- Every stationary distribution of the swap chain is uniform. -/
private theorem swapChain_stationary (w : Fin 2 → ℝ) (hw1 : ∑ i, w i = 1)
    (hw : w ᵥ* swapChain = w) : w = fun _ => 1 / 2 := by
  have h0 := congrFun hw 0
  simp only [vecMul, dotProduct, Fin.sum_univ_two, swapChain, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one] at h0
  rw [Fin.sum_univ_two] at hw1
  funext i
  fin_cases i <;> simp <;> linarith

/-- The Abel resolvent of the periodic swap chain converges to the matrix with all entries
`1 / 2`. -/
example : Tendsto (fun u : ℝ => u • (1 - (1 - u) • swapChain)⁻¹) (𝓝[>] 0)
    (𝓝 (of fun _ _ => (1 / 2 : ℝ))) :=
  tendsto_smul_inv_one_sub_smul_nhdsGT_zero swapChain_mem (π := fun _ => 1 / 2)
    fun w _ hw1 hw => swapChain_stationary w hw1 hw

/-- Without reachability the stationary distribution need not be unique: both point masses are
stationary for the identity chain on two states. -/
example : ¬ ∃! π : Fin 2 → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
    π ᵥ* (1 : Matrix (Fin 2) (Fin 2) ℝ) = π := by
  rintro ⟨π, -, hπ⟩
  have h0 : Pi.single (0 : Fin 2) (1 : ℝ) = π := hπ _ ⟨fun i => by
    by_cases h : i = 0 <;> simp [h], by simp, vecMul_one _⟩
  have h1 : Pi.single (1 : Fin 2) (1 : ℝ) = π := hπ _ ⟨fun i => by
    by_cases h : i = 1 <;> simp [h], by simp, vecMul_one _⟩
  have := congrFun (h0.trans h1.symm) 0
  simp at this

end MathlibExtTest.Probability.AbelResolvent
