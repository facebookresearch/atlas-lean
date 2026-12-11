/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GeneNetworkRankOne
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for rank-one perturbations of gene network chains

`DomainsTest.Biology.GeneNetworkRankOne.periodic_chain_correction` applies
`WantedExt.Biology.GeneNetworkRankOneWanted.stationaryDistribution_rankOne` to a periodic
two-state chain with a nonzero perturbation, checking its stationary vector and fundamental
matrix. A further example derives the gene-flipping stationary-distribution formula.
-/

public section

namespace DomainsTest.Biology.GeneNetworkRankOne

open Matrix
open MathlibExt.Probability.FiniteMarkovChainConvergence
open WantedExt.Biology.GeneNetworkRankOneWanted

private noncomputable def transition : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private noncomputable def control : Fin 2 → ℝ := ![1, 0]
private noncomputable def changeRow : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
private noncomputable def stationary : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private theorem transition_stochastic : transition ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [transition]
  · intro i
    fin_cases i <;> norm_num [transition, Fin.sum_univ_two]

private theorem controlled_stochastic :
    transition + vecMulVec control changeRow ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply, vecHead, vecTail]
  · intro i
    fin_cases i <;>
      norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply,
        vecHead, vecTail, Fin.sum_univ_two]

private theorem transition_irreducible : transition.IsIrreducible := by
  apply (isIrreducible_iff_exists_pow_pos
    (fun i j => nonneg_of_mem_rowStochastic transition_stochastic (i := i) (j := j))).2
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨2, by decide, ?_⟩
    norm_num [transition, pow_two, mul_apply, Fin.sum_univ_two]
  · exact ⟨1, by decide, by norm_num [transition]⟩
  · exact ⟨1, by decide, by norm_num [transition]⟩
  · refine ⟨2, by decide, ?_⟩
    norm_num [transition, pow_two, mul_apply, Fin.sum_univ_two]

private theorem controlled_irreducible :
    (transition + vecMulVec control changeRow).IsIrreducible := by
  apply (isIrreducible_iff_exists_pow_pos
    (fun i j => nonneg_of_mem_rowStochastic controlled_stochastic (i := i) (j := j))).2
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨1, by decide, ?_⟩
    norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply, vecHead, vecTail]
  · refine ⟨1, by decide, ?_⟩
    norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply, vecHead, vecTail]
  · refine ⟨1, by decide, ?_⟩
    norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply, vecHead, vecTail]
  · refine ⟨2, by decide, ?_⟩
    norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply, vecHead, vecTail,
      pow_two, mul_apply, Fin.sum_univ_two]

private theorem transition_fundamental :
    fundamentalMatrix transition stationary = !![3 / 4, 1 / 4; 1 / 4, 3 / 4] := by
  change (1 - transition + vecMulVec (fun _ => 1) stationary)⁻¹ = _
  apply inv_eq_right_inv
  dsimp only [transition, stationary]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [transition, stationary, mul_apply, Fin.sum_univ_two, vecMulVec_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, vecHead, vecTail]

/-- `DomainsTest.Biology.GeneNetworkRankOne.periodic_chain_correction` verifies the stationary
vector and fundamental matrix of a nonzero perturbation of the periodic two-state swap chain. -/
theorem periodic_chain_correction :
    ∃ ρ : Fin 2 → ℝ, ρ = ![2 / 3, 1 / 3] ∧
      ρ ᵥ* (!![1 / 2, 1 / 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = ρ ∧
      fundamentalMatrix !![1 / 2, 1 / 2; 1, 0] ρ = !![8 / 9, 1 / 9; 2 / 9, 7 / 9] := by
  have hπ0 : ∀ y, 0 ≤ stationary y := by intro y; fin_cases y <;> norm_num [stationary]
  have hπ1 : ∑ y, stationary y = 1 := by norm_num [stationary, Fin.sum_univ_two]
  have hπP : stationary ᵥ* transition = stationary := by
    ext y
    fin_cases y <;> norm_num [stationary, transition, vecMul, dotProduct, Fin.sum_univ_two]
  have hb : ∑ y, changeRow y = 0 := by norm_num [changeRow, Fin.sum_univ_two]
  have h := stationaryDistribution_rankOne transition control changeRow stationary
    transition_stochastic transition_irreducible hb controlled_stochastic controlled_irreducible
    hπ0 hπ1 hπP
  have hQeq : transition + vecMulVec control changeRow = !![1 / 2, 1 / 2; 1, 0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply,
        vecHead, vecTail]
  refine ⟨(exists_stationary controlled_stochastic).choose, ?_, ?_, ?_⟩
  · symm
    apply h.2.1
    · norm_num [Fin.sum_univ_two]
    · ext y
      fin_cases y <;>
        norm_num [transition, control, changeRow, vecMulVec_apply, Matrix.add_apply,
          vecHead, vecTail, vecMul, dotProduct, Fin.sum_univ_two]
  · rw [← hQeq]
    exact (exists_stationary controlled_stochastic).choose_spec.2.2
  · rw [← hQeq, h.2.2.2.2.2.2]
    rw [transition_fundamental]
    dsimp only [stationary, control, changeRow]
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [stationary, control, changeRow, mul_apply, vecMul, mulVec, dotProduct,
        Fin.sum_univ_two, vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, vecHead, vecTail]

example {n : ℕ} (P : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (x : Fin n → Bool) (g : Fin n) (π : (Fin n → Bool) → ℝ)
    (hP : P ∈ rowStochastic ℝ (Fin n → Bool)) (hirr : P.IsIrreducible)
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (hπP : π ᵥ* P = π)
    (hQ : P + vecMulVec (Pi.single x 1)
      (fun y => P (Function.update x g (!(x g))) y - P x y) ∈
        rowStochastic ℝ (Fin n → Bool))
    (hQirr : (P + vecMulVec (Pi.single x 1)
      (fun y => P (Function.update x g (!(x g))) y - P x y)).IsIrreducible) :
    let b := fun y => P (Function.update x g (!(x g))) y - P x y
    let Z := fundamentalMatrix P π
    (exists_stationary hQ).choose =
      π + (π x / (1 - b ⬝ᵥ (Z *ᵥ Pi.single x 1))) • (b ᵥ* Z) := by
  classical
  have hb : ∑ y, (P (Function.update x g (!(x g))) y - P x y) = 0 := by
    rw [Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP,
      sum_row_of_mem_rowStochastic hP, sub_self]
  have h := stationaryDistribution_rankOne P (Pi.single x 1)
    (fun y => P (Function.update x g (!(x g))) y - P x y) π hP hirr hb hQ hQirr
    hπ0 hπ1 hπP
  simpa using h.2.2.2.2.1

end DomainsTest.Biology.GeneNetworkRankOne
