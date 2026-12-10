/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.IdealPOVM
public import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis

/-!
# Tests: the ideal local-term test of the local Hamiltonian problem
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace CslibTest.Complexity.Classes.QMA

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms idealAcceptProb_eq_sqNorm_sub
#print axioms idealAcceptProb_eq_one_sub
#print axioms idealAcceptProb_mem_Icc
#print axioms hamiltonian_eq_sum_embedTerm
#print axioms idealAcceptProb_embedTerm_eq_one_sub

/-- T1, accepting outcome and `1/m`: one zero term is accepted with probability `1` (accepting on
`H_j` would give `0`, a weight `1/(m+1)` would give `1/2`). -/
theorem idealPOVM_zero_term (n : ℕ) :
    idealAcceptProb (fun _ : Fin 1 => (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      (zeroState n) = 1 := by
  have hψ : (star (zeroState n) ⬝ᵥ (zeroState n)).re = 1 := by
    rw [← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
  simp [idealAcceptProb, hψ]
#print axioms idealPOVM_zero_term

/-- T2: one identity term is never accepted. -/
theorem idealPOVM_one_term (n : ℕ) :
    idealAcceptProb (fun _ : Fin 1 => (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      (zeroState n) = 0 := by
  rw [idealAcceptProb_eq_one_sub _ zero_lt_one (sqNorm_zeroState n)]
  simp [Matrix.one_mulVec, ← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
#print axioms idealPOVM_one_term

/-- T3, uniform choice: the terms `0` and `1` give `1/2` (choosing the first term with
probability `p` would give `p`). -/
theorem idealPOVM_uniform (n : ℕ) :
    idealAcceptProb ![(0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), 1] (zeroState n) = 1 / 2 := by
  have hψ : (star (zeroState n) ⬝ᵥ (zeroState n)).re = 1 := by
    rw [← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
  simp [idealAcceptProb, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hψ]
#print axioms idealPOVM_uniform

/-- T4, `m = 0`: the empty test accepts with weight `0`, while `1 - E/0 = 1`; the identity needs
`0 < m`. -/
theorem idealPOVM_no_terms (n : ℕ) (H : Fin 0 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) :
    idealAcceptProb H ψ = 0 ∧
      1 - (star ψ ⬝ᵥ ((∑ j, H j) *ᵥ ψ)).re / ((0 : ℕ) : ℝ) = 1 := by
  constructor
  · simp [idealAcceptProb]
  · simp
#print axioms idealPOVM_no_terms

/-- T5, normalization: on the zero vector the weight is `0`, not `1 - E/m = 1`. -/
theorem idealPOVM_zero_vector (n : ℕ) :
    idealAcceptProb (fun _ : Fin 1 => (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) 0 = 0 := by
  simp [idealAcceptProb]
#print axioms idealPOVM_zero_vector

/-- T6, the Loewner bounds: `H = 2` gives `-1` and `H = -1` gives `2`, outside `[0, 1]`. -/
theorem idealPOVM_out_of_range (n : ℕ) :
    idealAcceptProb (fun _ : Fin 1 => (2 : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
        (zeroState n) = -1 ∧
      idealAcceptProb (fun _ : Fin 1 => -(1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
        (zeroState n) = 2 := by
  constructor
  · rw [idealAcceptProb_eq_sqNorm_sub _ _ zero_lt_one]
    simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, ← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
    norm_num
  · rw [idealAcceptProb_eq_sqNorm_sub _ _ zero_lt_one]
    simp [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, Complex.neg_re,
      ← sqNorm_eq_re_star_dotProduct, sqNorm_zeroState]
    norm_num
#print axioms idealPOVM_out_of_range

/-- T7, the hypotheses of `idealAcceptProb_mem_Icc` are satisfiable. -/
theorem idealPOVM_mem_Icc_instance (n : ℕ) :
    idealAcceptProb ![(0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), 1] (zeroState n) ∈
      Set.Icc (0 : ℝ) 1 := by
  apply idealAcceptProb_mem_Icc
  · intro j
    fin_cases j
    · simpa using Matrix.PosSemidef.zero
    · simpa using Matrix.PosSemidef.one
  · intro j
    fin_cases j
    · simpa using Matrix.PosSemidef.one
    · simpa using Matrix.PosSemidef.zero
  · exact sqNorm_zeroState n
#print axioms idealPOVM_mem_Icc_instance

/-- T8, multiplicity and positions: a repeated term is counted twice; the empty list gives `0`. -/
theorem idealPOVM_hamiltonian_pair (n : ℕ) (t : LocalTerm) :
    hamiltonian n [t, t] = embedTerm n t + embedTerm n t ∧ hamiltonian n [] = 0 := by
  constructor
  · rw [hamiltonian_eq_sum_embedTerm]
    simp [Fin.sum_univ_two]
  · rw [hamiltonian_eq_sum_embedTerm]
    simp
#print axioms idealPOVM_hamiltonian_pair

/-- T9, `H` is the sum of the terms and the value depends on `ψ`: two copies of the accepting
projector `Π` of the circuit layer give `1 - Re ⟪ψ, 2Π ψ⟫ / 2 = 1 - acceptProb ψ`. -/
theorem idealPOVM_acceptProjector_pair {N : ℕ} {ψ : Fin (2 ^ N) → ℂ} (hψ : sqNorm ψ = 1) :
    idealAcceptProb ![acceptProjector N, acceptProjector N] ψ = 1 - acceptProb ψ := by
  rw [idealAcceptProb_eq_one_sub _ zero_lt_two hψ]
  simp [Fin.sum_univ_two, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    acceptProb_eq_re_star_dotProduct_acceptProjector_mulVec, add_self_div_two]
#print axioms idealPOVM_acceptProjector_pair

private theorem embedEmpty_zero :
    embedTerm 2 ((0, 1, []) : LocalTerm) = 0 := by
  ext s t
  simp [embedTerm, matrixOfEntries, toComplex, toRat]
  intro _
  rfl

/-- T10, the 2-local specialization on a concrete list: the term on qubits `0, 1` with no listed
entries encodes the zero matrix, so the test accepts `|00⟩` with probability `1`. -/
theorem idealPOVM_embedTerm_instance :
    idealAcceptProb (fun j : Fin [((0, 1, []) : LocalTerm)].length =>
      embedTerm 2 [((0, 1, []) : LocalTerm)][j]) (zeroState 2) = 1 := by
  have hm : 0 < [((0, 1, []) : LocalTerm)].length := by simp
  have hψ : sqNorm (zeroState 2) = 1 := sqNorm_zeroState 2
  have hHam : hamiltonian 2 [((0, 1, []) : LocalTerm)] = 0 := by
    rw [hamiltonian_eq_sum_embedTerm]
    simp [embedEmpty_zero]
  rw [idealAcceptProb_embedTerm_eq_one_sub _ hm hψ]
  rw [hHam]
  simp
#print axioms idealPOVM_embedTerm_instance

/-- T11, the adapter's sign and denominator: two copies of a term give one minus its quadratic
form, `1 - 2 Re ⟪ψ, h̃ ψ⟫ / 2`. -/
theorem idealPOVM_embedTerm_pair (n : ℕ) (t : LocalTerm) {ψ : Fin (2 ^ n) → ℂ}
    (hψ : sqNorm ψ = 1) :
    idealAcceptProb (fun j : Fin [t, t].length => embedTerm n [t, t][j]) ψ =
      1 - (star ψ ⬝ᵥ (embedTerm n t *ᵥ ψ)).re := by
  rw [idealAcceptProb_embedTerm_eq_one_sub _ (by simp) hψ,
    hamiltonian_eq_sum_embedTerm]
  simp [Fin.sum_univ_two, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    add_self_div_two]
#print axioms idealPOVM_embedTerm_pair

end CslibTest.Complexity.Classes.QMA
