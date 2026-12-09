/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.SpinExchangeIdentity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the spin-exchange operator identity

The swap matrix, three triplet generators and the singlet generator test the two-spin
identities with nonzero spin and coupling scales. A three-site open chain tests distinct-site
exchange, the weighted Hamiltonian expansion and commutation with chain reversal. Swapping
the first two sites does not preserve the couplings.

Source: "Pauli matrices", Wikipedia, section "Relation with the permutation operator" (revision
1385026714). The originals, P. A. M. Dirac, *Quantum mechanics of many-electron systems*,
Proceedings of the Royal Society of London A 123 (1929), 714–733, and W. Heisenberg, *Zur Theorie
des Ferromagnetismus*, Zeitschrift für Physik 49 (1928), 619–636, are cited for attribution only and
were not consulted.
-/

open Matrix Kronecker Complex

namespace MathlibExtTest.Physics.SpinExchangeIdentity

private def swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix Prod.swap id

private theorem swap_tensor (u v : Fin 2 → ℂ) :
    swap *ᵥ (fun p => u p.1 * v p.2) = fun p => v p.1 * u p.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [swap, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Matrix.one_apply, mul_comm]

private def σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

private def dot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a, σ a ⊗ₖ σ a

private def tp (u v : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => u p.1 * v p.2

private def up : Fin 2 → ℂ := ![1, 0]

private def dn : Fin 2 → ℂ := ![0, 1]

private def triplet : Fin 3 → Fin 2 × Fin 2 → ℂ :=
  ![tp up up, tp dn dn, tp up dn + tp dn up]

private def singlet : Fin 2 × Fin 2 → ℂ := tp up dn - tp dn up

private def Sym : Submodule ℂ (Fin 2 × Fin 2 → ℂ) :=
  Submodule.span ℂ {tp up up, tp dn dn, tp up dn + tp dn up}

private def Anti : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := Submodule.span ℂ {singlet}

private theorem triplet_mem (a : Fin 3) : triplet a ∈ Sym := by
  apply Submodule.subset_span
  fin_cases a <;> simp [triplet]

private theorem singlet_mem : singlet ∈ Anti := Submodule.subset_span (by simp)

example : (∀ a, triplet a ≠ 0) ∧ singlet ≠ 0 := by
  constructor
  · intro a h
    fin_cases a
    · have h := congrFun h (0, 0)
      norm_num [triplet, tp, up, dn] at h
    · have h := congrFun h (1, 1)
      norm_num [triplet, tp, up, dn] at h
    · have h := congrFun h (0, 1)
      norm_num [triplet, tp, up, dn] at h
  · intro h
    have h := congrFun h (0, 1)
    norm_num [singlet, tp, up, dn] at h

example : swap = (1 / 2 : ℂ) • (1 + dot) ∧ dot = 2 • swap - 1 :=
  (MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).1

example : Module.finrank ℂ Sym = 3 ∧ (∀ a, dot *ᵥ triplet a = triplet a) ∧
    dot *ᵥ singlet = (-3 : ℂ) • singlet := by
  have h := (MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).2.1
  exact ⟨h.1, fun a => h.2.1 (triplet a) (triplet_mem a), h.2.2 singlet singlet_mem⟩

private noncomputable def S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => (3 / 2 : ℂ) • σ a

private noncomputable def S₁S₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a, S a ⊗ₖ S a

private noncomputable def SS : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ a, (S a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ S a) ^ 2

example : S₁S₂ = (9 / 4 : ℂ) • (2 • swap - 1) ∧ SS = (9 : ℂ) • (1 + swap) ∧
    (∀ a, SS *ᵥ triplet a = (18 : ℂ) • triplet a) ∧ SS *ᵥ singlet = 0 := by
  have h := (MathlibExt.Physics.spin_exchange_identity 3 swap swap_tensor).2.2.1
  norm_num only [Complex.ofReal_ofNat] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h.1
  · exact h.2.1
  · intro a
    exact h.2.2.1 (triplet a) (triplet_mem a)
  · exact h.2.2.2 singlet singlet_mem

example : (∀ a, (-(3 : ℂ) • S₁S₂) *ᵥ triplet a = (-(27 / 4) : ℂ) • triplet a) ∧
    (-(3 : ℂ) • S₁S₂) *ᵥ singlet = (81 / 4 : ℂ) • singlet := by
  have h := (MathlibExt.Physics.spin_exchange_identity 3 swap swap_tensor).2.2.2.1 3
  norm_num only [Complex.ofReal_ofNat] at h
  exact ⟨fun a => h.1 (triplet a) (triplet_mem a), h.2 singlet singlet_mem⟩

private def site3 (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  Matrix.of fun s t => A (s i) (t i) *
    ∏ k ∈ Finset.univ.erase i, (if s k = t k then 1 else 0)

private def perm3 (π : Equiv.Perm (Fin 3)) : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ).submatrix (fun s => s ∘ π) id

private def dot3 (i j : Fin 3) : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  ∑ a, site3 (σ a) i * site3 (σ a) j

private def J3 : Fin 3 → Fin 3 → ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

private theorem J3_symmetric (i j : Fin 3) : J3 i j = J3 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [J3]

private theorem J3_reversal (i j : Fin 3) :
    J3 ((Equiv.swap 0 2) i) ((Equiv.swap 0 2) j) = J3 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [J3, Equiv.swap_apply_def]

private def H3 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  -∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J3 i j : ℂ) • dot3 i j

example : dot3 0 2 = 2 • perm3 (Equiv.swap 0 2) - 1 := by
  have h := (MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).2.2.2.2
    3 J3 J3_symmetric
  exact h.1 0 2 (by decide)

example : H3 = (-2 : ℂ) • (perm3 (Equiv.swap 0 1) + perm3 (Equiv.swap 1 2)) +
    (2 : ℂ) • 1 := by
  have h := (MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).2.2.2.2
    3 J3 J3_symmetric
  have hbase : H3 = (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (-2 * (J3 i j : ℂ)) • perm3 (Equiv.swap i j)) +
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J3 i j : ℂ)) • 1 := h.2.1
  have hf0 : Finset.univ.filter (fun j : Fin 3 => 0 < j) = {1, 2} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 3 => 1 < j) = {2} := by decide
  have hf2 : Finset.univ.filter (fun j : Fin 3 => 2 < j) = ∅ := by decide
  rw [hbase]
  simp only [Fin.sum_univ_three, hf0, hf1, hf2, Finset.sum_insert,
    Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_singleton,
    Finset.sum_empty, add_zero]
  norm_num [J3]

example : Commute H3 (perm3 (Equiv.swap 0 2)) := by
  have h := (MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).2.2.2.2
    3 J3 J3_symmetric
  exact h.2.2 (Equiv.swap 0 2) J3_reversal

example : ¬ ∀ i j : Fin 3, J3 ((Equiv.swap 0 1) i) ((Equiv.swap 0 1) j) = J3 i j := by
  intro h
  have h := h 1 2
  norm_num [J3, Equiv.swap_apply_def] at h

example : (Equiv.swap (0 : Fin 3) 2) 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2) 2 = 0 ∧
    perm3 (Equiv.swap 0 2) ≠ 1 ∧ H3 ≠ 0 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h
    have h := congrArg (fun M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ =>
      M ![0, 0, 1] ![0, 0, 1]) h
    norm_num [perm3, Matrix.submatrix_apply, Matrix.one_apply,
      Function.comp_def, funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_def] at h
  · intro h
    have h := congrArg (fun M : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ =>
      M ![0, 0, 0] ![0, 0, 0]) h
    have hd : ∀ i j : Fin 3, i ≠ j → dot3 i j = 2 • perm3 (Equiv.swap i j) - 1 := by
      exact ((MathlibExt.Physics.spin_exchange_identity 2 swap swap_tensor).2.2.2.2
        3 J3 J3_symmetric).1
    norm_num [H3, J3, Fin.sum_univ_succ, Finset.sum_filter, hd,
      two_smul, perm3, Matrix.submatrix_apply, Matrix.one_apply,
      Function.comp_def, funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_def] at h

end MathlibExtTest.Physics.SpinExchangeIdentity
