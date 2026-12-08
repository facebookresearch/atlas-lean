/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.QuantumInformation.SymplecticGramSchmidt

/-!
# Tests for symplectic Gram–Schmidt

A nonzero isotropic line on three qubits leaves two logical pairs. These tests extract
the orthogonal dimension, all diagonal and off-diagonal mixed pairings, isotropy of both
families, and a four-dimensional direct complement. A symplectic plane fails isotropy.

Sources: J. Preskill, *Lecture Notes for Physics 229: Quantum Information and
Computation*, Chapter 7 (1998), Section 7.9.4, equation (7.145),
https://www.preskill.caltech.edu/ph229/notes/chap7.pdf;
D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis
(1997), arXiv:quant-ph/9705052, Section 4.1, equations (4.3)–(4.6).
-/

@[expose] public section

namespace CSLibExtTest.QuantumInformation.SymplecticGramSchmidt

open Cslib.CodingTheory.PauliGroup
open MathlibExt.QuantumInformation.SymplecticGramSchmidtWanted

private abbrev E := (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)

private def e : E := (Pi.single 0 1, 0)

private noncomputable def V : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {e}

private theorem e_ne_zero : e ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E => v.1 0) h
  simp [e] at h0

private theorem isotropic : ∀ v ∈ V, ∀ w ∈ V, symplecticForm 3 v w = 0 := by
  intro v hv w hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp [isAlt_symplecticForm.self_eq_zero]

private theorem dimension : Module.finrank (ZMod 2) V = 3 - 2 := by
  exact finrank_span_singleton e_ne_zero

example : V ≤ (symplecticForm 3).flip.orthogonal V ∧
    Module.finrank (ZMod 2) ((symplecticForm 3).flip.orthogonal V) = 5 := by
  have h := symplectic_gram_schmidt 3 2 (by decide) V isotropic dimension
  exact ⟨h.1, h.2.1⟩

example : ∃ z x : Fin 2 → E,
    (∀ i, z i ∈ (symplecticForm 3).flip.orthogonal V) ∧
    (∀ i, x i ∈ (symplecticForm 3).flip.orthogonal V) ∧
    (∀ i j, symplecticForm 3 (z i) (z j) = 0) ∧
    (∀ i j, symplecticForm 3 (x i) (x j) = 0) ∧
    symplecticForm 3 (z 0) (x 0) = 1 ∧ symplecticForm 3 (z 1) (x 1) = 1 ∧
    symplecticForm 3 (z 0) (x 1) = 0 ∧ symplecticForm 3 (z 1) (x 0) = 0 ∧
    let W := Submodule.span (ZMod 2) (Set.range z ∪ Set.range x)
    (symplecticForm 3).flip.orthogonal V = V ⊔ W ∧ Disjoint V W ∧
      Module.finrank (ZMod 2) W = 4 := by
  obtain ⟨_, hd, z, x, hz, hx, hzz, hxx, hzx, hs, hdis⟩ :=
    symplectic_gram_schmidt 3 2 (by decide) V isotropic dimension
  refine ⟨z, x, hz, hx, hzz, hxx, ?_, ?_, ?_, ?_, hs, hdis, ?_⟩
  · simpa using hzx 0 0
  · simpa using hzx 1 1
  · simpa using hzx 0 1
  · simpa using hzx 1 0
  · have h := Submodule.finrank_sup_add_finrank_inf_eq V
      (Submodule.span (ZMod 2) (Set.range z ∪ Set.range x))
    rw [← hs, hdis.eq_bot, finrank_bot, hd, dimension] at h
    omega

example : ¬ (∀ v ∈ Submodule.span (ZMod 2) ({e, (0, Pi.single 0 1)} : Set E),
    ∀ w ∈ Submodule.span (ZMod 2) ({e, (0, Pi.single 0 1)} : Set E),
      symplecticForm 3 v w = 0) := by
  intro h
  have hp := h e (Submodule.subset_span (by simp))
    (0, Pi.single 0 1) (Submodule.subset_span (by simp))
  simp [e, symplecticForm_apply] at hp

end CSLibExtTest.QuantumInformation.SymplecticGramSchmidt
