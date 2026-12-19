/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Quantum.PauliXZ
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Jordan–Wigner transformation of the quantum Ising chain

## i. Overview

The Hilbert space is the finite computational basis of `N` qubits. Pauli and
Jordan–Wigner operators are complex matrices on this basis, using the existing XZ
Pauli representation. The bit `0` has spin `Z = +1` and no fermion; the bit `1` has
spin `Z = -1` and one fermion.

For the periodic chain, the interaction is `-J X_j X_(j+1)` and the transverse field
is `-h Z_j`. A chain with `n + 1` sites retains its last-to-first bond, including
the self-bond at `n = 0` and the two directed bonds at `n = 1`.

## ii. Key results

* `annihilation_creation_car`, `annihilation_car`, `creation_car`: concrete fermion CAR.
* `annihilation_adjoint`, `occupation_eq`: complex adjoints and the site occupation matrix.
* `spin_hamiltonian_eq`: the periodic spin Hamiltonian equals the Majorana expression.
* `parity_hamiltonian`, `spin_hamiltonian_adjoint`: parity conservation and self-adjointness.
* `sector_boundary`: the even sector has the antiperiodic sign, the odd sector the periodic sign.
* `parity_block_decomposition`: the two projected blocks reconstruct the Hamiltonian.

Diagonalization, the energy spectrum and thermal traces are separate results.

## iii. Table of contents

* A. Computational-basis Pauli and Jordan–Wigner matrices.
* B. Ising Hamiltonians and parity sectors.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§1, (16)–(20), pp. 8–9; §2, (23)–(33), pp. 9–11)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

open MathlibExt.Quantum.PauliXZ

/-! ## A. Computational-basis Pauli and Jordan–Wigner matrices -/

/-- The computational basis `Fin N → ZMod 2` of `N` qubits, also the occupation basis
of `N` fermions. Bit `0` is empty and bit `1` is occupied. -/
abbrev Basis (N : ℕ) := Fin N → ZMod 2

/-- A complex operator on the full `2^N`-dimensional computational basis. -/
abbrev Operator (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

/-- The bit mask on `N` sites that is `1` at site `j` and `0` elsewhere. -/
def siteMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k = j then 1 else 0

/-- The bit mask on `N` sites that is `1` at sites strictly before `j` and `0` elsewhere. -/
def prefixMask {N : ℕ} (j : Fin N) : Basis N := fun k => if k < j then 1 else 0

/-- Pauli `X` at site `j`, acting on the full computational basis. -/
noncomputable def spinX {N : ℕ} (j : Fin N) : Operator N := pauliXZ (siteMask j) 0

/-- Pauli `Z` at site `j`; bit `0` has eigenvalue `+1`. -/
noncomputable def spinZ {N : ℕ} (j : Fin N) : Operator N := pauliXZ 0 (siteMask j)

/-- The first Jordan–Wigner Majorana at site `j`, the preceding `Z` string times `X_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16), p. 8)][mbeng2024quantumIsing]. -/
noncomputable def majoranaX {N : ℕ} (j : Fin N) : Operator N :=
  pauliXZ (siteMask j) (prefixMask j)

/-- The second Jordan–Wigner Majorana at site `j`, the preceding `Z` string times `Y_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16), p. 8)][mbeng2024quantumIsing]. -/
noncomputable def majoranaY {N : ℕ} (j : Fin N) : Operator N :=
  Complex.I • pauliXZ (siteMask j) (prefixMask j + siteMask j)

/-- On `N` qubits, the annihilation matrix `(a_j + i b_j)/2` at site `j`, where
`a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`. -/
noncomputable def annihilation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j + Complex.I • majoranaY j)

/-- On `N` qubits, the creation matrix `(a_j - i b_j)/2` at site `j`, where
`a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`. -/
noncomputable def creation {N : ℕ} (j : Fin N) : Operator N :=
  (1 / 2 : ℂ) • (majoranaX j - Complex.I • majoranaY j)

/-- The site occupation operator, as the product of creation and annihilation matrices. -/
noncomputable def occupation {N : ℕ} (j : Fin N) : Operator N :=
  creation j * annihilation j

/-- Total fermion parity, diagonal with sign `(-1)` to the total occupation number. -/
noncomputable def parity (N : ℕ) : Operator N := pauliXZ 0 (fun _ => 1)

private lemma bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private lemma bit_add_self (x : ZMod 2) : x + x = 0 := by
  rcases bit_cases x with rfl | rfl <;> decide

private lemma mask_add_self {N : ℕ} (v : Basis N) : v + v = 0 := by
  funext k
  exact bit_add_self (v k)

private lemma phase (s : ZMod 2) : (-1 : ℂ) ^ s.val = if s = 0 then 1 else -1 := by
  have v1 : (1 : ZMod 2).val = 1 := by decide
  rcases bit_cases s with rfl | rfl <;> norm_num [v1]

private lemma pauli_zero (N : ℕ) : pauliXZ (0 : Basis N) 0 = (1 : Operator N) := by
  classical
  ext y x
  simp [pauliXZ_apply, Matrix.one_apply]

private lemma dot_site {N : ℕ} (v : Basis N) (j : Fin N) : v ⬝ᵥ siteMask j = v j := by
  classical
  simp [dotProduct, siteMask, mul_ite]

/-- The underlying Pauli string of either Majorana, before its complex scalar. -/
private def stringMask {N : ℕ} (j : Fin N) (b : Bool) : Basis N :=
  prefixMask j + if b then siteMask j else 0

/-- The unsigned XZ string underlying the two Jordan–Wigner Majoranas. -/
private noncomputable def core {N : ℕ} (j : Fin N) (b : Bool) : Operator N :=
  pauliXZ (siteMask j) (stringMask j b)

private lemma core_square {N : ℕ} (j : Fin N) (b : Bool) :
    core j b * core j b = (if b then (-1 : ℂ) else 1) • (1 : Operator N) := by
  unfold core
  rw [pauliXZ_mul, dot_site, mask_add_self, mask_add_self, pauli_zero]
  cases b <;> simp [stringMask, prefixMask, siteMask, phase]

private lemma core_swap {N : ℕ} (j k : Fin N) (b c : Bool) (hjk : j ≠ k) :
    core j b * core k c = -(core k c * core j b) := by
  unfold core
  rw [pauliXZ_mul, pauliXZ_mul, dot_site, dot_site]
  have hkj : k ≠ j := Ne.symm hjk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hn : ¬ k < j := not_lt_of_gt hlt
    cases b <;> cases c <;>
      simp [stringMask, prefixMask, siteMask, hjk, hkj, hlt, hn, phase, add_comm]
  · have hn : ¬ j < k := not_lt_of_gt hgt
    cases b <;> cases c <;>
      simp [stringMask, prefixMask, siteMask, hjk, hkj, hgt, hn, phase, add_comm]

private lemma majoranaX_core {N : ℕ} (j : Fin N) : majoranaX j = core j false := by
  simp [majoranaX, core, stringMask]

private lemma majoranaY_core {N : ℕ} (j : Fin N) : majoranaY j = Complex.I • core j true := by
  simp [majoranaY, core, stringMask]

/-- Each first Majorana squares to the identity on the computational basis. -/
lemma majoranaX_square {N : ℕ} (j : Fin N) : majoranaX j * majoranaX j = 1 := by
  rw [majoranaX_core, core_square]
  simp

/-- Each second Majorana squares to the identity on the computational basis. -/
lemma majoranaY_square {N : ℕ} (j : Fin N) : majoranaY j * majoranaY j = 1 := by
  rw [majoranaY_core, Matrix.smul_mul, Matrix.mul_smul, smul_smul, core_square]
  simp [Complex.I_mul_I]

/-- On `N` qubits, for every site `j`, `a_j b_j = i Z_j`, where
`a_j = (∏_{r<j} Z_r) X_j`, `b_j = (∏_{r<j} Z_r) Y_j` and `Z_j` is `+1` on bit `0`. -/
theorem majoranaXY_same {N : ℕ} (j : Fin N) :
    majoranaX j * majoranaY j = Complex.I • spinZ j := by
  unfold majoranaX majoranaY spinZ
  rw [Matrix.mul_smul, pauliXZ_mul, dot_site]
  have hz : prefixMask j + (prefixMask j + siteMask j) = siteMask j := by
    rw [← add_assoc, mask_add_self, zero_add]
  simp [prefixMask, mask_add_self, hz]

/-- On `N` qubits, for every site `j`, `b_j a_j = -i Z_j`, where
`a_j = (∏_{r<j} Z_r) X_j`, `b_j = (∏_{r<j} Z_r) Y_j` and `Z_j` is `+1` on bit `0`. -/
lemma majoranaYX_same {N : ℕ} (j : Fin N) :
    majoranaY j * majoranaX j = (-Complex.I) • spinZ j := by
  unfold majoranaX majoranaY spinZ
  rw [Matrix.smul_mul, pauliXZ_mul, dot_site]
  have hz : (prefixMask j + siteMask j) + prefixMask j = siteMask j := by
    rw [add_comm (prefixMask j) (siteMask j), add_assoc, mask_add_self, add_zero]
  simp [prefixMask, siteMask, mask_add_self, hz, phase]

/-- On `N` qubits, for any sites `j,k`, `a_j a_k + a_k a_j = 2 δ_jk I`,
where `a_j = (∏_{r<j} Z_r) X_j` and `δ_jk` is one for equal sites and zero otherwise.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, p. 6; (16), p. 8)][mbeng2024quantumIsing].
The Majorana identity is derived here from the fermion CAR and Jordan–Wigner expressions. -/
theorem majoranaX_car {N : ℕ} (j k : Fin N) :
    majoranaX j * majoranaX k + majoranaX k * majoranaX j =
      if j = k then (2 : ℂ) • (1 : Operator N) else 0 := by
  by_cases hjk : j = k
  · subst k
    classical
    simp only [majoranaX_square]
    ext y x
    by_cases hxy : y = x <;>
      norm_num [Matrix.smul_apply, smul_eq_mul, hxy]
  · rw [ite_eq_right hjk]
    simp only [majoranaX_core]
    rw [core_swap j k false false hjk]
    simp

/-- The mixed Majoranas anticommute at all sites, including the same site. -/
theorem majoranaXY_car {N : ℕ} (j k : Fin N) :
    majoranaX j * majoranaY k + majoranaY k * majoranaX j = 0 := by
  by_cases hjk : j = k
  · subst k
    rw [majoranaXY_same, majoranaYX_same]
    module
  · simp only [majoranaX_core, majoranaY_core, Matrix.mul_smul, Matrix.smul_mul,
      ← smul_add]
    rw [core_swap j k false true hjk]
    simp

/-- On `N` qubits, for any sites `j,k`, `b_j b_k + b_k b_j = 2 δ_jk I`,
where `b_j = (∏_{r<j} Z_r) Y_j` and `δ_jk` is one for equal sites and zero otherwise.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, p. 6; (16), p. 8)][mbeng2024quantumIsing].
The Majorana identity is derived here from the fermion CAR and Jordan–Wigner expressions. -/
theorem majoranaY_car {N : ℕ} (j k : Fin N) :
    majoranaY j * majoranaY k + majoranaY k * majoranaY j =
      if j = k then (2 : ℂ) • (1 : Operator N) else 0 := by
  by_cases hjk : j = k
  · subst k
    classical
    simp only [majoranaY_square]
    ext y x
    by_cases hxy : y = x <;>
      norm_num [Matrix.smul_apply, smul_eq_mul, hxy]
  · rw [ite_eq_right hjk]
    simp only [majoranaY_core, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [core_swap j k true true hjk]
    simp

/-- On `N` qubits, for any sites `j,k`, `c_j c_k† + c_k† c_j = δ_jk I`,
where `c_j = (a_j + i b_j)/2`, `a_j = (∏_{r<j} Z_r) X_j`,
`b_j = (∏_{r<j} Z_r) Y_j` and `δ_jk` is one for equal sites and zero otherwise.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, p. 6)][mbeng2024quantumIsing]. -/
theorem annihilation_creation_car {N : ℕ} (j k : Fin N) :
    annihilation j * creation k + creation k * annihilation j =
      if j = k then (1 : Operator N) else 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) +
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) +
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) -
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) := by
      simp only [annihilation, creation, Matrix.smul_mul, Matrix.mul_smul,
        add_mul, mul_add, sub_mul, mul_sub]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      by_cases hjk : j = k <;> simp [hjk]
      module

/-- The annihilation matrices anticommute.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, p. 6)][mbeng2024quantumIsing]. -/
theorem annihilation_car {N : ℕ} (j k : Fin N) :
    annihilation j * annihilation k + annihilation k * annihilation j = 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) -
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) +
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) +
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) := by
      simp only [annihilation, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      module

/-- The creation matrices anticommute.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, p. 6)][mbeng2024quantumIsing]. -/
theorem creation_car {N : ℕ} (j k : Fin N) :
    creation j * creation k + creation k * creation j = 0 := by
  calc
    _ = (1 / 4 : ℂ) • (majoranaX j * majoranaX k + majoranaX k * majoranaX j) -
        (1 / 4 : ℂ) • (majoranaY j * majoranaY k + majoranaY k * majoranaY j) -
        (Complex.I / 4) • (majoranaX j * majoranaY k + majoranaY k * majoranaX j) -
        (Complex.I / 4) • (majoranaX k * majoranaY j + majoranaY j * majoranaX k) := by
      simp only [creation, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub]
      simp only [smul_smul]
      match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]
    _ = _ := by
      rw [majoranaX_car, majoranaY_car, majoranaXY_car, majoranaXY_car]
      module

/-- Site occupation is `(1 - Z_j) / 2`, as an equality of matrices.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16), p. 8)][mbeng2024quantumIsing]. -/
theorem occupation_eq {N : ℕ} (j : Fin N) :
    occupation j = (1 / 2 : ℂ) • (1 - spinZ j) := by
  unfold occupation annihilation creation
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, sub_mul]
  rw [majoranaX_square, majoranaY_square, majoranaXY_same, majoranaYX_same]
  simp only [smul_smul]
  match_scalars <;> ring_nf <;> norm_num [pow_two, Complex.I_mul_I]

private lemma phase_add (s t : ZMod 2) :
    (-1 : ℂ) ^ (s + t).val = (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ t.val := by
  have v1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  have v2 : (2 : ZMod 2).val = 0 := by decide
  rcases bit_cases s with rfl | rfl <;> rcases bit_cases t with rfl | rfl <;>
    norm_num [v1, v2, h2]

private lemma pauli_adjoint {N : ℕ} (a b : Basis N) :
    (pauliXZ a b).conjTranspose = (-1 : ℂ) ^ (b ⬝ᵥ a).val • pauliXZ a b := by
  classical
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  have hiff : (x = y + a) ↔ (y = x + a) := by
    constructor <;> intro h
    · rw [h, add_assoc, mask_add_self, add_zero]
    · rw [h, add_assoc, mask_add_self, add_zero]
  by_cases h : y = x + a
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    have hd : b ⬝ᵥ y = b ⬝ᵥ x + b ⬝ᵥ a := by rw [h, dotProduct_add]
    rw [hd, phase_add]
    simp only [star_mul, star_pow, star_neg, star_one]
  · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
    simp

/-- The first Majorana is self-adjoint in the computational-basis representation. -/
lemma majoranaX_adjoint {N : ℕ} (j : Fin N) :
    (majoranaX j).conjTranspose = majoranaX j := by
  unfold majoranaX
  rw [pauli_adjoint, dot_site]
  simp [prefixMask]

/-- The second Majorana is self-adjoint in the computational-basis representation. -/
lemma majoranaY_adjoint {N : ℕ} (j : Fin N) :
    (majoranaY j).conjTranspose = majoranaY j := by
  unfold majoranaY
  rw [Matrix.conjTranspose_smul, pauli_adjoint, dot_site]
  simp [prefixMask, siteMask, phase, Complex.star_def]

/-- The creation matrix is the complex adjoint of the annihilation matrix. -/
theorem annihilation_adjoint {N : ℕ} (j : Fin N) :
    (annihilation j).conjTranspose = creation j := by
  unfold annihilation creation
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    majoranaX_adjoint, majoranaY_adjoint]
  simp [Complex.star_def, sub_eq_add_neg]

/-- Pauli `X` is self-adjoint on the full computational basis. -/
lemma spinX_adjoint {N : ℕ} (j : Fin N) : (spinX j).conjTranspose = spinX j := by
  unfold spinX
  rw [pauli_adjoint]
  simp

/-- Pauli `Z` is self-adjoint on the full computational basis. -/
lemma spinZ_adjoint {N : ℕ} (j : Fin N) : (spinZ j).conjTranspose = spinZ j := by
  unfold spinZ
  rw [pauli_adjoint]
  simp

/-- Spin flips at any two sites commute, including when the sites coincide. -/
lemma spinX_commute {N : ℕ} (j k : Fin N) : spinX j * spinX k = spinX k * spinX j := by
  unfold spinX
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [add_comm]

/-- Total parity is self-adjoint on the full computational basis. -/
lemma parity_adjoint (N : ℕ) : (parity N).conjTranspose = parity N := by
  unfold parity
  rw [pauli_adjoint]
  simp

/-- A single spin flip squares to the identity on the computational basis. -/
lemma spinX_square {N : ℕ} (j : Fin N) : spinX j * spinX j = 1 := by
  unfold spinX
  rw [pauliXZ_mul]
  simp [mask_add_self, pauli_zero]

/-- On `N` qubits, `(X_j X_k)_{y,x}` is one when `y = x + e_j + e_k` and zero
otherwise, where `e_j` is one at site `j` and zero elsewhere and addition is in
`(ZMod 2)^N`. This includes `j = k`, when both flips cancel. -/
lemma spinXX_apply {N : ℕ} (j k : Fin N) (y x : Basis N) :
    (spinX j * spinX k) y x = if y = x + (siteMask j + siteMask k) then 1 else 0 := by
  unfold spinX
  rw [pauliXZ_mul]
  simp [pauliXZ_apply]

/-- The `Z_j` matrix is diagonal with eigenvalue `(-1)` to the occupation bit. -/
lemma spinZ_apply {N : ℕ} (j : Fin N) (y x : Basis N) :
    spinZ j y x = if y = x then (-1 : ℂ) ^ (x j).val else 0 := by
  unfold spinZ
  rw [pauliXZ_apply, dotProduct_comm, dot_site]
  simp

/-! ## B. Ising Hamiltonians and parity sectors -/

/-- On `n + 1` qubits, the open-chain operator
`-J ∑_{j=0}^{n-1} X_j X_(j+1) - h ∑_{j=0}^n Z_j`, for real coupling `J` and field `h`. -/
noncomputable def openSpinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  -(J : ℂ) • (∑ j : Fin n, spinX j.castSucc * spinX j.succ) -
    (h : ℂ) • (∑ j : Fin (n + 1), spinZ j)

/-- On `n + 1` qubits, the periodic operator
`H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`, for real `J` and `h`.
The closing bond is retained: `n = 0` includes the self-bond and `n = 1` counts both directed
bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (23), p. 9)][mbeng2024quantumIsing]. -/
noncomputable def spinHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  openSpinHamiltonian n J h - (J : ℂ) • (spinX (Fin.last n) * spinX 0)

/-- On `n + 1` qubits, the operator
`i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1))`, for real `J` and `h`, where
`a_j = (∏_{k<j} Z_k) X_j` and `b_j = (∏_{k<j} Z_k) Y_j`. -/
noncomputable def bulkHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  Complex.I • ((h : ℂ) • (∑ j : Fin (n + 1), majoranaX j * majoranaY j) +
    (J : ℂ) • (∑ j : Fin n, majoranaY j.castSucc * majoranaX j.succ))

/-- On `n + 1` qubits, the Majorana operator
`i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - i J P b_n a₀`, for real `J` and `h`.
Here `a_j = (∏_{k<j} Z_k) X_j`, `b_j = (∏_{k<j} Z_k) Y_j` and `P = ∏_{k=0}^n Z_k`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16)–(20), pp. 8–9;
§2, (24)–(27), p. 10)][mbeng2024quantumIsing]. -/
noncomputable def fermionHamiltonian (n : ℕ) (J h : ℝ) : Operator (n + 1) :=
  bulkHamiltonian n J h - (Complex.I * (J : ℂ)) •
    (parity (n + 1) * majoranaY (Fin.last n) * majoranaX 0)

/-- On `N` qubits, `(I + P)/2` for `odd = false` (even parity) and
`(I - P)/2` for `odd = true` (odd parity), where `P = ∏_{j=0}^{N-1} Z_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (28), p. 10)][mbeng2024quantumIsing]. -/
noncomputable def parityProjector (N : ℕ) (odd : Bool) : Operator N :=
  (1 / 2 : ℂ) • (1 + (if odd then (-1 : ℂ) else 1) • parity N)

/-- On `n + 1` qubits, for real `J`, `h` and parity `q`, the quadratic operator
`ℍ_q = i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - (-1)^q i J b_n a₀`,
where `a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.
Here `q = 0` (`odd = false`) gives the antiperiodic boundary sign and
`q = 1` (`odd = true`) gives the periodic one. The operator acts on the full
space before multiplication by a parity projector.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (31), p. 11)][mbeng2024quantumIsing].
The uniform Ising Majorana expression is derived here from the fermionic expression. -/
noncomputable def sectorHamiltonian (n : ℕ) (J h : ℝ) (odd : Bool) : Operator (n + 1) :=
  bulkHamiltonian n J h +
    (if odd then Complex.I * (J : ℂ) else -(Complex.I * (J : ℂ))) •
      (majoranaY (Fin.last n) * majoranaX 0)

private lemma prefix_successor {n : ℕ} (j : Fin n) :
    prefixMask j.succ = prefixMask j.castSucc + siteMask j.castSucc := by
  have hl : j.castSucc.val = j.val := rfl
  have hr : j.succ.val = j.val + 1 := rfl
  ext k
  by_cases hk : k = j.castSucc
  · subst k
    simp [prefixMask, siteMask]
  · have hv : k.val ≠ j.val := by
      intro h
      exact hk (Fin.ext h)
    by_cases hlt : k < j.castSucc
    · have hlt' : k < j.succ := by omega
      simp [prefixMask, siteMask, hk, hlt, hlt']
    · have hlt' : ¬ k < j.succ := by omega
      simp [prefixMask, siteMask, hk, hlt, hlt']

private lemma prefix_last (n : ℕ) :
    prefixMask (Fin.last n) + siteMask (Fin.last n) = (fun _ => 1 : Basis (n + 1)) := by
  have hl : (Fin.last n).val = n := rfl
  ext k
  by_cases hk : k = Fin.last n
  · subst k
    simp [prefixMask, siteMask]
  · have hv : k.val ≠ n := by
      intro h
      exact hk (Fin.ext h)
    have hlt : k < Fin.last n := by omega
    simp [prefixMask, siteMask, hk, hlt]

private lemma prefix_zero (n : ℕ) : prefixMask (0 : Fin (n + 1)) = 0 := by
  funext k
  simp [prefixMask]

/-- Total fermion parity squares to the identity on the full computational basis. -/
lemma parity_square (N : ℕ) : parity N * parity N = 1 := by
  unfold parity
  rw [pauliXZ_mul]
  simp [mask_add_self, pauli_zero]

/-- For every natural `n` and every `j < n`, on `n + 1` qubits,
`b_j a_(j+1) = i X_j X_(j+1)`, where
`a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16)–(17), p. 8)][mbeng2024quantumIsing]. -/
theorem neighbor_product {n : ℕ} (j : Fin n) :
    majoranaY j.castSucc * majoranaX j.succ =
      Complex.I • (spinX j.castSucc * spinX j.succ) := by
  have hne : j.succ ≠ j.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hnot : ¬ j.succ < j.castSucc := by
    change ¬ j.val + 1 < j.val
    omega
  unfold majoranaY majoranaX spinX
  rw [Matrix.smul_mul, pauliXZ_mul, pauliXZ_mul, dot_site, prefix_successor]
  simp [mask_add_self, prefixMask, siteMask, hne, hnot]

/-- For every natural `n`, on `n + 1` qubits, `b_n a₀ = -i P X_n X₀`, where
`P = ∏_{j=0}^n Z_j`, `a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.
At `n = 0` this is `b₀ a₀ = -i P`, since `X₀ X₀ = I`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (18)–(20), pp. 8–9)][mbeng2024quantumIsing]. -/
theorem boundary_product (n : ℕ) :
    majoranaY (Fin.last n) * majoranaX (0 : Fin (n + 1)) =
      (-Complex.I) • (parity (n + 1) * spinX (Fin.last n) * spinX 0) := by
  unfold majoranaY majoranaX parity spinX
  rw [Matrix.smul_mul, pauliXZ_mul, dot_site]
  simp only [prefix_last, prefix_zero]
  rw [Matrix.mul_assoc, pauliXZ_mul]
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul, add_zero]
  rw [pauliXZ_mul, dotProduct_add, dot_site, dot_site]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  simp [phase, h2]

private lemma parity_boundary_product (n : ℕ) :
    parity (n + 1) * majoranaY (Fin.last n) * majoranaX (0 : Fin (n + 1)) =
      (-Complex.I) • (spinX (Fin.last n) * spinX 0) := by
  rw [Matrix.mul_assoc, boundary_product, Matrix.mul_smul]
  simp only [← Matrix.mul_assoc, parity_square, Matrix.one_mul]

/-- For every natural `n` and real `J`, `h`, the open-chain operator on `n + 1` qubits
`-J ∑_{j=0}^{n-1} X_j X_(j+1) - h ∑_{j=0}^n Z_j` equals
`i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1))`, where
`a_j = (∏_{k<j} Z_k) X_j` and `b_j = (∏_{k<j} Z_k) Y_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§1, (16)–(20), pp. 8–9;
§2, (24)–(25), p. 10)][mbeng2024quantumIsing]. -/
theorem bulk_eq_open (n : ℕ) (J h : ℝ) :
    bulkHamiltonian n J h = openSpinHamiltonian n J h := by
  unfold bulkHamiltonian openSpinHamiltonian
  simp_rw [majoranaXY_same, neighbor_product]
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  rw [smul_comm (h : ℂ) Complex.I, smul_comm (J : ℂ) Complex.I,
    ← smul_add, smul_smul, Complex.I_mul_I]
  module

/-- For every natural `n` and real `J`, `h`, the periodic operator on `n + 1` qubits
`-J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j` equals
`i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - i J P b_n a₀`.
Here `a_j = (∏_{k<j} Z_k) X_j`, `b_j = (∏_{k<j} Z_k) Y_j` and `P = ∏_{j=0}^n Z_j`.
The closing bond includes the one-site self-bond and both directed bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (23)–(27), pp. 9–10)][mbeng2024quantumIsing]. -/
theorem spin_hamiltonian_eq (n : ℕ) (J h : ℝ) :
    spinHamiltonian n J h = fermionHamiltonian n J h := by
  unfold spinHamiltonian fermionHamiltonian
  rw [bulk_eq_open, parity_boundary_product, smul_smul]
  have hc : Complex.I * (J : ℂ) * (-Complex.I) = (J : ℂ) := by
    rw [mul_neg, mul_comm Complex.I (J : ℂ), mul_assoc, Complex.I_mul_I,
      mul_neg_one, neg_neg]
  rw [hc]

/-- Pauli `Z` commutes with total parity. -/
lemma parity_spinZ {N : ℕ} (j : Fin N) :
    parity N * spinZ j = spinZ j * parity N := by
  unfold parity spinZ
  rw [pauliXZ_mul, pauliXZ_mul]
  simp [add_comm]

/-- A single spin flip anticommutes with total parity. -/
lemma parity_spinX {N : ℕ} (j : Fin N) :
    parity N * spinX j = -(spinX j * parity N) := by
  unfold parity spinX
  rw [pauliXZ_mul, pauliXZ_mul, dot_site]
  simp [phase]

private lemma parity_spinXX {N : ℕ} (j k : Fin N) :
    parity N * (spinX j * spinX k) = (spinX j * spinX k) * parity N := by
  rw [← Matrix.mul_assoc, parity_spinX, neg_mul, Matrix.mul_assoc,
    parity_spinX, mul_neg, neg_neg, Matrix.mul_assoc]

/-- For every natural `n` and real `J`, `h`, total parity `P = ∏_{j=0}^n Z_j` commutes with
the periodic Ising operator on `n + 1` qubits:
`P H = H P`, where `H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, pp. 9–11)][mbeng2024quantumIsing]. -/
theorem parity_hamiltonian (n : ℕ) (J h : ℝ) :
    parity (n + 1) * spinHamiltonian n J h = spinHamiltonian n J h * parity (n + 1) := by
  unfold spinHamiltonian openSpinHamiltonian
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [parity_spinXX, parity_spinZ]

/-- For every natural `n` and real `J`, `h`, the periodic Ising operator on `n + 1` qubits
`H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j` satisfies `H* = H`.
The closing bond includes the one-site self-bond and both directed bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (23), p. 9)][mbeng2024quantumIsing]. -/
theorem spin_hamiltonian_adjoint (n : ℕ) (J h : ℝ) :
    (spinHamiltonian n J h).conjTranspose = spinHamiltonian n J h := by
  unfold spinHamiltonian openSpinHamiltonian
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, spinX_adjoint, spinZ_adjoint]
  simp_rw [spinX_commute]
  simp [Complex.star_def]

/-- The even and odd fermion-parity projectors sum to the identity. -/
lemma parity_projectors_add (N : ℕ) :
    parityProjector N false + parityProjector N true = 1 := by
  simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  module

/-- Both fermion-parity projectors are idempotent. -/
lemma parity_projector_square (N : ℕ) (odd : Bool) :
    parityProjector N odd * parityProjector N odd = parityProjector N odd := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, neg_mul, mul_neg,
      Matrix.one_mul, Matrix.mul_one, parity_square]
  all_goals module

/-- For every natural `N`, on `N` qubits, `P₀ P₁ = 0`, where
`P₀ = (I + P)/2`, `P₁ = (I - P)/2` and `P = ∏_{j=0}^{N-1} Z_j`. -/
lemma parity_projectors_mul (N : ℕ) :
    parityProjector N false * parityProjector N true = 0 := by
  simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_neg,
    Matrix.one_mul, Matrix.mul_one, parity_square]
  module

/-- Total parity acts as `+1` on the even projector and `-1` on the odd projector. -/
lemma parity_projector_eigen (N : ℕ) (odd : Bool) :
    parity N * parityProjector N odd =
      (if odd then (-1 : ℂ) else 1) • parityProjector N odd := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.mul_smul, mul_add, mul_neg, Matrix.mul_one, parity_square]
  all_goals module

/-- The parity projectors are self-adjoint. -/
lemma parity_projector_adjoint (N : ℕ) (odd : Bool) :
    (parityProjector N odd).conjTranspose = parityProjector N odd := by
  cases odd <;> simp [parityProjector, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, parity_adjoint]

private lemma parity_boundary_comm (n : ℕ) :
    parity (n + 1) * (majoranaY (Fin.last n) * majoranaX 0) =
      (majoranaY (Fin.last n) * majoranaX 0) * parity (n + 1) := by
  have hc : Commute (parity (n + 1))
      (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) :=
    (Commute.refl (parity (n + 1))).mul_right (parity_spinXX (Fin.last n) 0)
  have he : parity (n + 1) * (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) =
      (parity (n + 1) * (spinX (Fin.last n) * spinX 0)) * parity (n + 1) := hc
  rw [boundary_product, Matrix.mul_smul, Matrix.smul_mul]
  simpa only [Matrix.mul_assoc] using congrArg (fun M => (-Complex.I) • M) he

/-- For every natural `n`, real `J`, `h` and parity `q`, `H P_q = ℍ_q P_q` on `n + 1` qubits.
Here `H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`,
`P₀ = (I + ∏ Z_j)/2` and `P₁ = (I - ∏ Z_j)/2` project onto even and odd fermion parity.
The quadratic operators are
`ℍ_q = i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - (-1)^q i J b_n a₀`,
where `a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.
Their boundary signs are antiperiodic for `q = 0` and periodic for `q = 1`.
The closing bond includes the one-site self-bond and both directed
bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (28)–(33), pp. 10–11)][mbeng2024quantumIsing]. -/
theorem sector_boundary (n : ℕ) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      sectorHamiltonian n J h odd * parityProjector (n + 1) odd := by
  have hb : (parity (n + 1) * majoranaY (Fin.last n) * majoranaX 0) *
      parityProjector (n + 1) odd = (if odd then (-1 : ℂ) else 1) •
        ((majoranaY (Fin.last n) * majoranaX 0) * parityProjector (n + 1) odd) := by
    rw [Matrix.mul_assoc (parity (n + 1)) (majoranaY (Fin.last n)) (majoranaX 0),
      parity_boundary_comm, Matrix.mul_assoc, parity_projector_eigen, Matrix.mul_smul]
  rw [spin_hamiltonian_eq]
  unfold fermionHamiltonian sectorHamiltonian
  simp only [sub_mul, add_mul, Matrix.smul_mul]
  rw [hb]
  cases odd <;> simp [sub_eq_add_neg, neg_smul, smul_neg]

/-- For every natural `n`, real `J`, `h` and parity `q`, `H P_q = P_q H`
on `n + 1` qubits, where
`H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`,
`P₀ = (I + ∏_{j=0}^n Z_j)/2` and `P₁ = (I - ∏_{j=0}^n Z_j)/2`. -/
lemma hamiltonian_projector_commute (n : ℕ) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      parityProjector (n + 1) odd * spinHamiltonian n J h := by
  cases odd <;>
    simp only [parityProjector, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
  all_goals
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_neg, neg_mul,
      Matrix.mul_one, Matrix.one_mul]
  all_goals rw [parity_hamiltonian]

/-- For every natural `n`, real `J`, `h` and parity `q`, the periodic Ising Hamiltonian on
`n + 1` qubits satisfies `P_q H P_q = P_q ℍ_q P_q`. Here
`H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`,
`P₀ = (I + ∏ Z_j)/2` projects onto even fermion parity and
`P₁ = (I - ∏ Z_j)/2` projects onto odd fermion parity. The quadratic operators are
`ℍ_q = i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - (-1)^q i J b_n a₀`,
where `a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.
Their boundary signs are antiperiodic for `q = 0` and periodic for `q = 1`.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (28)–(33), pp. 10–11)][mbeng2024quantumIsing]. -/
theorem sector_sandwich (n : ℕ) (J h : ℝ) (odd : Bool) :
    parityProjector (n + 1) odd * spinHamiltonian n J h * parityProjector (n + 1) odd =
      parityProjector (n + 1) odd * sectorHamiltonian n J h odd *
        parityProjector (n + 1) odd := by
  simpa only [Matrix.mul_assoc] using
    congrArg (fun M => parityProjector (n + 1) odd * M) (sector_boundary n J h odd)

/-- For every natural `n` and real `J`, `h`, the periodic Ising Hamiltonian on `n + 1` qubits
is `H = P₀ ℍ₀ P₀ + P₁ ℍ₁ P₁`, where
`H = -J ∑_{j=0}^{n-1} X_j X_(j+1) - J X_n X₀ - h ∑_{j=0}^n Z_j`,
`P₀ = (I + ∏ Z_j)/2` and `P₁ = (I - ∏ Z_j)/2` project onto even and odd fermion parity.
The quadratic operators are
`ℍ_q = i (h ∑_{j=0}^n a_j b_j + J ∑_{j=0}^{n-1} b_j a_(j+1)) - (-1)^q i J b_n a₀`,
where `a_j = (∏_{r<j} Z_r) X_j` and `b_j = (∏_{r<j} Z_r) Y_j`.
Their boundary signs are antiperiodic for `q = 0` and periodic for `q = 1`.
The closing bond includes the one-site self-bond and both directed
bonds of the two-site ring.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§2, (29)–(33), pp. 10–11)][mbeng2024quantumIsing]. -/
theorem parity_block_decomposition (n : ℕ) (J h : ℝ) :
    spinHamiltonian n J h =
      parityProjector (n + 1) false * sectorHamiltonian n J h false *
        parityProjector (n + 1) false +
      parityProjector (n + 1) true * sectorHamiltonian n J h true *
        parityProjector (n + 1) true := by
  rw [← sector_sandwich, ← sector_sandwich,
    ← hamiltonian_projector_commute n J h false,
    ← hamiltonian_projector_commute n J h true]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, parity_projector_square,
    parity_projector_square, ← mul_add, parity_projectors_add, Matrix.mul_one]

end PhyslibExt.CondensedMatter.QuantumIsingJordanWigner

end
