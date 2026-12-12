/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic Gram–Schmidt over `ZMod 2`

An isotropic subspace of dimension `n - k`, with `k ≤ n`, admits a direct complement
inside its symplectic orthogonal space with a symplectic basis of `k` pairs.
The proof restricts the form to a linear complement and uses the linear Darboux theorem.

Sources: J. Preskill, *Lecture Notes for Physics 229: Quantum Information and
Computation*, Chapter 7 (1998), Section 7.9.4, equation (7.145),
https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis
(1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.3)–(4.6).
-/

@[expose] public section

namespace MathlibExt.QuantumInformation.SymplecticGramSchmidtWanted

open Cslib.CodingTheory.PauliGroup

private theorem nondegenerate_complement (n : ℕ)
    (V W : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hVW : Disjoint V W)
    (hsup : V ⊔ W = (symplecticForm n).flip.orthogonal V) :
    ((symplecticForm n).restrict W).Nondegenerate := by
  let S := (symplecticForm n).flip.orthogonal V
  have hAlt : (symplecticForm n).flip.IsAlt := fun v => isAlt_symplecticForm v
  change V ⊔ W = S at hsup
  have hWS : W ≤ S := hsup ▸ le_sup_right
  apply (symplecticForm n).nondegenerate_restrict_of_disjoint_orthogonal
    isAlt_symplecticForm.isRefl
  rw [Submodule.disjoint_def]
  intro w hw horth
  have hwV : w ∈ V := by
    rw [← (symplecticForm n).flip.orthogonal_orthogonal
      nondegenerate_symplecticForm.flip hAlt.isRefl V]
    intro u hu
    change u ∈ S at hu
    obtain ⟨v, hv, t, ht, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hu)
    change symplecticForm n w (v + t) = 0
    have hzero : symplecticForm n w v = 0 := hWS hw v hv
    rw [map_add, hzero,
      isAlt_symplecticForm.isRefl t w (horth t ht), add_zero]
  exact Submodule.disjoint_def.mp hVW w hwV hw

private theorem basis_families {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : LinearMap.BilinForm (ZMod 2) E) (k : ℕ) (W : Submodule (ZMod 2) E)
    (b : Module.Basis (Fin k ⊕ Fin k) (ZMod 2) W)
    (hb : (B.restrict W).IsSymplecticBasis b) :
    ∃ z x : Fin k → E,
      (∀ i, z i ∈ W) ∧ (∀ i, x i ∈ W) ∧
      (∀ i j, B (z i) (z j) = 0) ∧ (∀ i j, B (x i) (x j) = 0) ∧
      (∀ i j, B (z i) (x j) = if i = j then 1 else 0) ∧
      Submodule.span (ZMod 2) (Set.range z ∪ Set.range x) = W := by
  classical
  let z : Fin k → E :=
    fun i => b (Sum.inl i)
  let x : Fin k → E :=
    fun i => b (Sum.inr i)
  refine ⟨z, x, (fun i => (b (Sum.inl i)).property),
    (fun i => (b (Sum.inr i)).property), hb.inl_inl, hb.inr_inr, hb.inl_inr, ?_⟩
  have hrange : Set.range z ∪ Set.range x = W.subtype '' Set.range b := by
    ext v
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨b (Sum.inl i), ⟨Sum.inl i, rfl⟩, rfl⟩
      · exact ⟨b (Sum.inr i), ⟨Sum.inr i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i | i, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  have hspan : Submodule.span (ZMod 2) (Set.range z ∪ Set.range x) = W := by
    rw [hrange, Submodule.span_image, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  exact hspan

/-- Symplectic Gram–Schmidt over `ZMod 2`: an isotropic subspace `V` of dimension
`n - k` has a symplectic complement of dimension `n + k` containing `V`, with
`k` pairs of vectors `z i`, `x i` spanning a direct complement to `V`. Each
family is isotropic, and the mixed pairings are the Kronecker delta.

The hypothesis `k ≤ n` makes explicit the range of the number of encoded
qubits and prevents truncated natural-number subtraction from admitting
`k > n`. The flipped form in `Vperp` gives the convention
`u ∈ Vperp ↔ ∀ v ∈ V, symplecticForm n u v = 0`. The spanning equality and
`Disjoint V W` express the internal direct sum.

Sources: J. Preskill, *Lecture Notes for Physics 229: Quantum Information and
Computation*, Chapter 7 (1998), Section 7.9.4, equation (7.145),
https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis
(1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.3)–(4.6). -/
public theorem symplectic_gram_schmidt (n k : ℕ) (hk : k ≤ n)
    (V : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hiso : ∀ v ∈ V, ∀ w ∈ V, symplecticForm n v w = 0)
    (hdim : Module.finrank (ZMod 2) V = n - k) :
    let Vperp := (symplecticForm n).flip.orthogonal V
    V ≤ Vperp ∧ Module.finrank (ZMod 2) Vperp = n + k ∧
      ∃ z x : Fin k → (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (∀ i, z i ∈ Vperp) ∧
        (∀ i, x i ∈ Vperp) ∧
        (∀ i j, symplecticForm n (z i) (z j) = 0) ∧
        (∀ i j, symplecticForm n (x i) (x j) = 0) ∧
        (∀ i j, symplecticForm n (z i) (x j) = if i = j then 1 else 0) ∧
        let W := Submodule.span (ZMod 2) (Set.range z ∪ Set.range x)
        Vperp = V ⊔ W ∧ Disjoint V W
    := by
  classical
  dsimp only
  let S := (symplecticForm n).flip.orthogonal V
  have hVS : V ≤ S := fun v hv w hw => hiso v hv w hw
  have hSdim : Module.finrank (ZMod 2) S = n + k := by
    have h := (symplecticForm n).flip.finrank_orthogonal
      nondegenerate_symplecticForm.flip V
    have hamb : Module.finrank (ZMod 2)
        ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 * n := by
      simp [Module.finrank_prod, two_mul]
    change Module.finrank (ZMod 2) S = _ at h
    rw [hamb, hdim] at h
    omega
  obtain ⟨W, hVW, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hVS
  have hWS : W ≤ S := hsup ▸ le_sup_right
  have hWdim : Module.finrank (ZMod 2) W = 2 * k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hsup, hVW.eq_bot, finrank_bot, hSdim, hdim] at h
    omega
  have hN := nondegenerate_complement n V W hVW hsup
  have hAW : ((symplecticForm n).restrict W).IsAlt := by
    intro w
    exact isAlt_symplecticForm (n := n) w
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_isSymplecticBasis_of_finrank_eq
    (B := (symplecticForm n).restrict W) hAW hN hWdim
  obtain ⟨z, x, hz, hx, hzz, hxx, hzx, hspan⟩ :=
    basis_families (symplecticForm n) k W b hb
  refine ⟨hVS, hSdim, z, x, (fun i => hWS (hz i)), (fun i => hWS (hx i)),
    hzz, hxx, hzx, ?_⟩
  rw [hspan]
  exact ⟨hsup.symm, hVW⟩

end MathlibExt.QuantumInformation.SymplecticGramSchmidtWanted
