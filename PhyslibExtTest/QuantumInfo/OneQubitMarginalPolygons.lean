/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.OneQubitMarginalPolygons

open PhyslibExt.QuantumInfo.MarginalPolygons

namespace PhyslibExtTest.QuantumInfo.MarginalPolygons

/-- The first polygon inequality is an equality, and the last qubit must be pure. -/
private noncomputable def boundary : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 4, 0]
/-- Each entry is a valid qubit eigenvalue, but their joint profile is impossible. -/
private noncomputable def outside : Fin 4 → ℝ := ![1 / 2, 1 / 8, 1 / 8, 1 / 8]

-- A single pure four-qubit state attains the boundary profile. When the other three eigenvalues
-- are all 1/8, their sum is only 3/8 and a first eigenvalue of 1/2 is impossible.
example : (∃ ψ : Ket (Fin 4 → Fin 2), ∀ i, smaller (marginal ψ i) = boundary i) ∧
    ¬(∃ ψ : Ket (Fin 4 → Fin 2), ∀ i, smaller (marginal ψ i) = outside i) := by
  have hb (i) : 0 ≤ boundary i ∧ boundary i ≤ 1 / 2 := by fin_cases i <;> norm_num [boundary]
  have ho (i) : 0 ≤ outside i ∧ outside i ≤ 1 / 2 := by fin_cases i <;> norm_num [outside]
  rw [exists_pure_iff boundary hb, exists_pure_iff outside ho]
  have total (f : Fin 4 → ℝ) (i : Fin 4) : ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i := by
    have e := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i); linarith
  simp_rw [total, Fin.sum_univ_four]; constructor
  · intro i; fin_cases i <;> norm_num [boundary]
  · intro h; have := h 0; norm_num [outside] at this

-- For two qubits the polygon conditions force equality of the smaller eigenvalues. The actual
-- marginal matrices need not be equal, and the test does not impose a shared eigenbasis.
example (ρ σ : MState (Fin 2)) :
    (∃ ψ : Ket (Fin 2 → Fin 2), marginal ψ 0 = ρ ∧ marginal ψ 1 = σ) ↔ smaller ρ = smaller σ := by
  let family := ![ρ, σ]
  have spec := exists_pure_marginals_iff family
  have left : (∃ ψ : Ket (Fin 2 → Fin 2), marginal ψ 0 = ρ ∧ marginal ψ 1 = σ) ↔
      (∃ ψ : Ket (Fin 2 → Fin 2), ∀ i, marginal ψ i = family i) := by
    constructor
    · rintro ⟨ψ, a, b⟩; exact ⟨ψ, fun i ↦ by fin_cases i <;> assumption⟩
    · rintro ⟨ψ, h⟩; exact ⟨ψ, h 0, h 1⟩
  rw [left, spec]; constructor
  · intro h
    have a := h 0; have b := h 1
    norm_num [family, Finset.sum_erase_eq_sub, Fin.sum_univ_two] at a b
    exact le_antisymm a b
  · intro h i; fin_cases i <;> simp [family, Finset.sum_erase_eq_sub, Fin.sum_univ_two, h]

end PhyslibExtTest.QuantumInfo.MarginalPolygons
