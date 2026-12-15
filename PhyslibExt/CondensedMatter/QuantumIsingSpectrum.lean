/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Exact energy spectrum of the two-site quantum Ising chain

## i. Overview

The periodic two-site transverse-field Ising Hamiltonian retains both directed
bonds, so the coupling is `-2 J X₀ X₁`. Its computational basis has an even
parity block and an odd parity block. This module uses the actual spin matrices
from `QuantumIsingJordanWigner`.

## ii. Main results

* `spin_hamiltonian_blocks`: the actual spin matrix splits into its even and odd blocks.
* `spin_charpoly`, `energy_roots`: its characteristic polynomial and four roots with multiplicity.
* `spin_spectrum_iff`, `spin_hasEigenvalue_iff`: the full physical spectrum and eigenvalues.
* `ground_energy`: the lowest energy, including zero-field and zero-coupling degeneracies.

## iii. Table of contents

* A. Finite parity blocks and their energy scale.
* B. Actual characteristic polynomial, energy roots and ground energy.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
The two-site calculation is an explicit finite specialization of that Hamiltonian.
-/

@[expose] public section

namespace PhyslibExt.CondensedMatter.QuantumIsingSpectrum

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open scoped BigOperators

/-- The even-parity block in the ordered computational states `00`, `11`. -/
def evenBlock (J h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * (h : ℂ), -2 * (J : ℂ); -2 * (J : ℂ), 2 * (h : ℂ)]

/-- The odd-parity block in the ordered computational states `10`, `01`. -/
def oddBlock (J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -2 * (J : ℂ); -2 * (J : ℂ), 0]

/-- The radius entering the two even-parity energies. -/
noncomputable def energyRadius (J h : ℝ) : ℝ := Real.sqrt (J ^ 2 + h ^ 2)

/-- The computational states ordered by parity: `00`, `11`, `10`, `01`. -/
def parityState : (Fin 2 ⊕ Fin 2) → Basis 2
  | .inl i => fun _ => if i = 0 then 0 else 1
  | .inr i => fun j => if j = i then 1 else 0

/-- The actual basis permutation from parity order to the spin computational basis. -/
def parityBasis : (Fin 2 ⊕ Fin 2) ≃ Basis 2 where
  toFun := parityState
  invFun := fun v => if v 0 = v 1 then .inl (if v 0 = 0 then 0 else 1)
                    else .inr (if v 0 = 1 then 0 else 1)
  left_inv := by decide
  right_inv := by decide

/-- The even states in the parity basis are the empty and doubly occupied states. -/
theorem parity_basis_even (i : Fin 2) :
    parityBasis (.inl i) = (fun _ => if i = 0 then 0 else 1 : Basis 2) := by
  rfl

private lemma val_one : (1 : ZMod 2).val = 1 := by decide

/-- The actual two-site spin Hamiltonian is the direct sum of its physical parity blocks. -/
theorem spin_hamiltonian_blocks (J h : ℝ) :
    Matrix.reindex parityBasis.symm parityBasis.symm (spinHamiltonian 1 J h) =
      Matrix.fromBlocks (evenBlock J h) 0 0 (oddBlock J) := by
  classical
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, parityBasis, parityState, spinHamiltonian,
      openSpinHamiltonian, Fin.sum_univ_one, Fin.sum_univ_two, spinXX_apply, spinZ_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      evenBlock, oddBlock, Matrix.fromBlocks, siteMask, val_one,
      funext_iff, Fin.forall_fin_two] <;>
    norm_num [Fin.sum_univ_two, Fin.forall_fin_two, val_one,
      show (2 : ZMod 2) = 0 from by decide,
      show (2 : Basis 2) = 0 from by decide, Fin.forall_fin_succ, Fin.sum_univ_succ] <;> ring
  all_goals split_ifs with hh
  all_goals try (exfalso; clear J h; revert hh; decide)
  all_goals ring

/-- The even-parity block has energies whose squares are `4 (J² + h²)`. -/
theorem evenBlock_charpoly (J h : ℝ) :
    (evenBlock J h).charpoly = Polynomial.X ^ 2 -
      Polynomial.C (4 * ((J : ℂ) ^ 2 + (h : ℂ) ^ 2)) := by
  norm_num [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply, evenBlock,
    map_mul, map_add, map_pow, map_ofNat]
  ring

/-- The odd-parity block has energies whose squares are `4 J²`. -/
theorem oddBlock_charpoly (J : ℝ) :
    (oddBlock J).charpoly = Polynomial.X ^ 2 - Polynomial.C (4 * (J : ℂ) ^ 2) := by
  norm_num [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply, oddBlock,
    map_mul, map_add, map_pow, map_ofNat]
  ring

/-- The characteristic polynomial of the actual spin Hamiltonian, with multiplicities. -/
theorem spin_charpoly (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (4 * ((J : ℂ) ^ 2 + (h : ℂ) ^ 2))) *
      (Polynomial.X ^ 2 - Polynomial.C (4 * (J : ℂ) ^ 2)) := by
  rw [← Matrix.charpoly_reindex parityBasis.symm, spin_hamiltonian_blocks,
    Matrix.charpoly_fromBlocks_zero₁₂, evenBlock_charpoly, oddBlock_charpoly]

/-- The physical even-sector energy scale is nonnegative. -/
theorem energyRadius_nonneg (J h : ℝ) : 0 ≤ energyRadius J h := by
  exact Real.sqrt_nonneg _

/-- The square of the energy scale is the coupling-field sum of squares. -/
theorem energyRadius_sq (J h : ℝ) : energyRadius J h ^ 2 = J ^ 2 + h ^ 2 := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg J) (sq_nonneg h))

/-- Four physical energy levels as a multiset, retaining degeneracies. -/
noncomputable def energies (J h : ℝ) : Multiset ℂ :=
  {-2 * (energyRadius J h : ℂ), 2 * (energyRadius J h : ℂ), -2 * (J : ℂ), 2 * (J : ℂ)}

/-- The characteristic polynomial factors into the four physical energy levels. -/
theorem spin_charpoly_factor (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly =
      (Polynomial.X - Polynomial.C (-2 * (energyRadius J h : ℂ))) *
      (Polynomial.X - Polynomial.C (2 * (energyRadius J h : ℂ))) *
      (Polynomial.X - Polynomial.C (-2 * (J : ℂ))) *
      (Polynomial.X - Polynomial.C (2 * (J : ℂ))) := by
  have hr : (energyRadius J h : ℂ) ^ 2 = (J : ℂ) ^ 2 + (h : ℂ) ^ 2 := by
    exact_mod_cast energyRadius_sq J h
  have hR : Polynomial.C (energyRadius J h : ℂ) ^ 2 =
      Polynomial.C (J : ℂ) ^ 2 + Polynomial.C (h : ℂ) ^ 2 := by
    simpa only [map_pow, map_add] using congrArg (Polynomial.C : ℂ → Polynomial ℂ) hr
  rw [spin_charpoly]
  simp only [map_mul, map_add, map_pow, map_neg, map_ofNat]
  rw [← hR]
  ring

/-- All four energy roots, with their multiplicities, come from the actual spin matrix. -/
theorem energy_roots (J h : ℝ) :
    (spinHamiltonian 1 J h).charpoly.roots = energies J h := by
  have hp : (spinHamiltonian 1 J h).charpoly =
      ((energies J h).map (fun e => Polynomial.X - Polynomial.C e)).prod := by
    rw [spin_charpoly_factor]
    simp [energies]
    ring
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C]

/-- The exact spectrum of the two-site spin Hamiltonian on its full physical space. -/
theorem spin_spectrum_iff (J h : ℝ) (E : ℂ) :
    E ∈ spectrum ℂ (spinHamiltonian 1 J h) ↔
      E = -2 * (energyRadius J h : ℂ) ∨ E = 2 * (energyRadius J h : ℂ) ∨
      E = -2 * (J : ℂ) ∨ E = 2 * (J : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic (spinHamiltonian 1 J h)).ne_zero,
    energy_roots]
  simp [energies]

/-- The exact energy classification also supplies ordinary nonzero eigenvectors. -/
theorem spin_hasEigenvalue_iff (J h : ℝ) (E : ℂ) :
    Module.End.HasEigenvalue (spinHamiltonian 1 J h).toLin' E ↔
      E = -2 * (energyRadius J h : ℂ) ∨ E = 2 * (energyRadius J h : ℂ) ∨
      E = -2 * (J : ℂ) ∨ E = 2 * (J : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin', spin_spectrum_iff]

/-- The same spectrum stated as real physical energies. -/
theorem real_spectrum_iff (J h E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 J h) ↔
      E = -2 * energyRadius J h ∨ E = 2 * energyRadius J h ∨
      E = -2 * J ∨ E = 2 * J := by
  rw [spin_spectrum_iff]
  norm_cast

/-- The even-sector energy scale dominates the absolute coupling. -/
theorem energyRadius_ge_abs (J h : ℝ) : |J| ≤ energyRadius J h := by
  have hr := energyRadius_sq J h
  have hn := energyRadius_nonneg J h
  have ha := abs_nonneg J
  nlinarith [sq_abs J, sq_nonneg h]

/-- The lowest energy of the actual spin Hamiltonian, including all zero-coupling degeneracies. -/
theorem ground_energy (J h : ℝ) :
    IsLeast {E : ℝ | (E : ℂ) ∈ spectrum ℂ (spinHamiltonian 1 J h)}
      (-2 * energyRadius J h) := by
  constructor
  · exact (real_spectrum_iff J h _).mpr (Or.inl rfl)
  · intro E hE
    have hR := energyRadius_nonneg J h
    have hJ := energyRadius_ge_abs J h
    have hl := neg_abs_le J
    have hu := le_abs_self J
    rcases (real_spectrum_iff J h E).mp hE with h | h | h | h <;> rw [h] <;> linarith

end PhyslibExt.CondensedMatter.QuantumIsingSpectrum
