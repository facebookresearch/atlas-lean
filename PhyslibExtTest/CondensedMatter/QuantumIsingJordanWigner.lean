/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Finite-chain physics examples and standard-only proof diagnostics. -/

namespace PhyslibExtTest.CondensedMatter.QuantumIsingJordanWigner

open PhyslibExt.CondensedMatter.QuantumIsingJordanWigner
open MathlibExt.Quantum.PauliXZ
open scoped BigOperators

private lemma val_one : (1 : ZMod 2).val = 1 := by decide

private lemma single_mask : siteMask (0 : Fin 1) = (fun _ => 1 : Basis 1) := by
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private lemma single_mask_ne_zero : (0 : Basis 1) ≠ siteMask (0 : Fin 1) := by
  intro h
  have hh := congrArg (fun v : Basis 1 => v 0) h
  norm_num [siteMask] at hh

private lemma single_mask_sum :
    (fun _ => 1 : Basis 1) + siteMask (0 : Fin 1) = 0 := by
  rw [single_mask]
  funext j
  exact CharTwo.add_self_eq_zero (1 : ZMod 2)

private lemma wrap_ne_left : siteMask (0 : Fin 3) + siteMask 2 ≠ siteMask 0 + siteMask 1 := by
  intro h
  have hh := congrArg (fun v : Basis 3 => v 2) h
  norm_num [siteMask] at hh

private lemma wrap_ne_right : siteMask (0 : Fin 3) + siteMask 2 ≠ siteMask 1 + siteMask 2 := by
  intro h
  have hh := congrArg (fun v : Basis 3 => v 0) h
  norm_num [siteMask] at hh

private lemma mask_two_ne_one : siteMask (2 : Fin 3) ≠ siteMask 1 := by
  intro h
  have hh := congrArg (fun v : Basis 3 => v 2) h
  norm_num [siteMask] at hh

private lemma mask_zero_ne_one : siteMask (0 : Fin 3) ≠ siteMask 1 := by
  intro h
  have hh := congrArg (fun v : Basis 3 => v 0) h
  norm_num [siteMask] at hh

private lemma wrap_eq : siteMask (0 : Fin 3) + siteMask 2 = siteMask 2 + siteMask 0 := by
  exact add_comm _ _

private lemma val_two : (2 : ZMod 2).val = 0 := by decide

-- one-site-energy
example : spinHamiltonian 0 2 3 (0 : Basis 1) 0 = -5 ∧
    spinHamiltonian 0 2 3 (fun _ => 1 : Basis 1) (fun _ => 1) = 1 := by
  constructor <;> norm_num [spinHamiltonian, openSpinHamiltonian, spinX_square,
    spinZ_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, val_one]

-- two-site-double-bond
example : spinHamiltonian 1 1 0 =
    (-2 : ℂ) • (spinX (0 : Fin 2) * spinX 1) := by
  norm_num [spinHamiltonian, openSpinHamiltonian, Fin.sum_univ_one]
  rw [spinX_commute (1 : Fin 2) 0]
  module

-- create-empty
example : creation (0 : Fin 1) (fun _ => 1 : Basis 1) 0 = 1 := by
  norm_num [creation, majoranaX, majoranaY, pauliXZ_apply, siteMask, prefixMask,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, dotProduct, Fin.sum_univ_one, single_mask]

-- annihilate-empty
example : annihilation (0 : Fin 1) (0 : Basis 1) 0 = 0 := by
  norm_num [annihilation, majoranaX, majoranaY, pauliXZ_apply, siteMask, prefixMask,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_one,
    single_mask_ne_zero]

-- pauli-exclusion
example : creation (0 : Fin 1) (0 : Basis 1) (fun _ => 1) = 0 := by
  norm_num [creation, majoranaX, majoranaY, pauliXZ_apply, siteMask, prefixMask,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, dotProduct, Fin.sum_univ_one, val_one,
    single_mask_sum]

-- parity-basis
example : parityProjector 1 false (0 : Basis 1) 0 = 1 ∧
    parityProjector 1 true (0 : Basis 1) 0 = 0 ∧
    parityProjector 1 false (fun _ => 1 : Basis 1) (fun _ => 1) = 0 ∧
    parityProjector 1 true (fun _ => 1 : Basis 1) (fun _ => 1) = 1 := by
  norm_num [parityProjector, parity, pauliXZ_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_one, val_one]

-- three-site-wrap
example : spinHamiltonian 2 1 0 (siteMask (0 : Fin 3) + siteMask 2) 0 = -1 := by
  norm_num [spinHamiltonian, openSpinHamiltonian, spinXX_apply, siteMask,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  rw [ite_eq_right mask_two_ne_one, ite_eq_right mask_zero_ne_one, ite_eq_left wrap_eq]
  norm_num

-- sector-boundary-sign
example : sectorHamiltonian 2 1 0 false (siteMask (0 : Fin 3) + siteMask 2) 0 = -1 ∧
    sectorHamiltonian 2 1 0 true (siteMask (0 : Fin 3) + siteMask 2) 0 = 1 := by
  constructor <;> (unfold sectorHamiltonian bulkHamiltonian
                   rw [boundary_product 2]
                   norm_num [neighbor_product, majoranaXY_same, spinX, parity,
                     pauliXZ_mul, pauliXZ_apply, spinXX_apply, siteMask,
                     Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.sub_apply,
                     Matrix.add_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two,
                     Fin.sum_univ_succ, Complex.I_mul_I, val_one, val_two,
                     wrap_ne_left, wrap_ne_right]
                   rw [ite_eq_right mask_two_ne_one, ite_eq_right mask_zero_ne_one,
                     ite_eq_left wrap_eq]
                   norm_num)

#print axioms majoranaX_car
#print axioms majoranaY_car
#print axioms majoranaXY_car
#print axioms annihilation_creation_car
#print axioms annihilation_adjoint
#print axioms occupation_eq
#print axioms neighbor_product
#print axioms boundary_product
#print axioms spin_hamiltonian_eq
#print axioms spin_hamiltonian_adjoint
#print axioms parity_hamiltonian
#print axioms parity_projector_square
#print axioms sector_boundary
#print axioms parity_block_decomposition

end PhyslibExtTest.CondensedMatter.QuantumIsingJordanWigner
