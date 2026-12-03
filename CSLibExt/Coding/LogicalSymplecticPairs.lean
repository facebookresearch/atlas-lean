/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
public import CSLibExt.Coding.PauliGroup

/-!
# Logical symplectic pairs for a binary stabilizer

Choose a linear complement of the stabilizer inside its symplectic orthogonal. The form
restricted to that complement is nondegenerate: a vector in its radical annihilates the
whole orthogonal and therefore belongs to the stabilizer as well. A symplectic basis of
the complement supplies the paired logical generators.

## References

* J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*,
  Chapter 7, §7.9.4, pp. 43–44, equation (7.145).
-/

open Module Submodule

namespace Cslib.CodingTheory.PauliGroup

private theorem nondegenerate_on_complement {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (B : LinearMap.BilinForm K E)
    (hB : B.IsAlt) (hN : B.Nondegenerate) {V L : Submodule K E}
    (hdis : Disjoint V L) (hsup : V ⊔ L = B.orthogonal V) : (B.restrict L).Nondegenerate := by
  apply B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl
  apply Submodule.disjoint_def.mpr
  intro x hxL hxO
  have hxV : x ∈ V := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hN hB.isRefl V]
    intro y hy
    rw [← hsup] at hy
    obtain ⟨v, hv, l, hl, rfl⟩ := Submodule.mem_sup.mp hy
    have leL : L ≤ B.orthogonal V := hsup ▸ le_sup_right
    rw [map_add, LinearMap.add_apply, leL hxL v hv, hxO l hl, add_zero]
  exact Submodule.disjoint_def.mp hdis x hxV hxL

/-- **Symplectic Gram–Schmidt for the binary Pauli space.** If an isotropic stabilizer `V`
spans `n - k` independent binary Pauli vectors on `n` qubits, with `k ≤ n`, its orthogonal
has dimension `n + k`. It is the internal direct sum of `V` and a space `L` with a symplectic
basis consisting of `k` logical Z vectors and `k` logical X vectors. Vectors within either
family pair to zero; the cross pairings are the Kronecker delta. This also covers `k = 0`.

Source: Preskill, *Quantum Error Correction*, §7.9.4, pp. 43–44, equation (7.145). -/
public theorem exists_logical_symplectic_pairs {n k : ℕ} (hk : k ≤ n)
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hV : (symplecticForm n).IsTotallyIsotropic V) (hd : finrank (ZMod 2) V = n - k) :
    V ≤ (symplecticForm n).orthogonal V ∧
      finrank (ZMod 2) ((symplecticForm n).orthogonal V) = n + k ∧
      ∃ L : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
        Disjoint V L ∧ V ⊔ L = (symplecticForm n).orthogonal V ∧
        ∃ b : Basis (Fin k ⊕ Fin k) (ZMod 2) L,
          ((symplecticForm n).restrict L).IsSymplecticBasis b := by
  have hamb : finrank (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = n + n := by simp
  have horth : finrank (ZMod 2) ((symplecticForm n).orthogonal V) = n + k := by
    rw [LinearMap.BilinForm.finrank_orthogonal nondegenerate_symplecticForm, hamb, hd]
    omega
  obtain ⟨L, hdis, hsum⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (show V ≤ (symplecticForm n).orthogonal V from hV)
  refine ⟨hV, horth, L, hdis, hsum, ?_⟩
  have hdim : finrank (ZMod 2) L = 2 * k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V L
    rw [hsum, horth, hdis.eq_bot, finrank_bot, add_zero, hd] at h
    omega
  exact LinearMap.BilinForm.exists_isSymplecticBasis_of_finrank_eq
    (fun x => isAlt_symplecticForm x.val) (nondegenerate_on_complement _ isAlt_symplecticForm
      nondegenerate_symplecticForm hdis hsum) hdim

end Cslib.CodingTheory.PauliGroup
