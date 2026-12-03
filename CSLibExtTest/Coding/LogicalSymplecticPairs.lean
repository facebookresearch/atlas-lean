/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Coding.LogicalSymplecticPairs

/-! Tests of the logical complement of a prescribed, nonzero stabilizer. -/

open Module Submodule Cslib.CodingTheory.PauliGroup

private abbrev Space (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

-- The span of one nonzero vector is isotropic for an alternating form.
private theorem line_isotropic {n : ℕ} (v : Space n) :
    (symplecticForm n).IsTotallyIsotropic (span (ZMod 2) {v}) := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
  simp [isAlt_symplecticForm v]

-- For a one-generator stabilizer on two qubits the orthogonal has dimension three.
-- The two logical vectors have pairing one and lie outside the stabilizer.
example (v : Space 2) (hv : v ≠ 0) :
    let V := span (ZMod 2) {v}
    finrank (ZMod 2) ((symplecticForm 2).orthogonal V) = 3 ∧
      ∃ z ∈ (symplecticForm 2).orthogonal V, ∃ x ∈ (symplecticForm 2).orthogonal V,
        z ∉ V ∧ x ∉ V ∧ symplecticForm 2 z x = 1 := by
  dsimp only
  let V := span (ZMod 2) {v}
  obtain ⟨_, hdim, L, hdis, hsum, b, hb⟩ := exists_logical_symplectic_pairs (n := 2) (k := 1)
    (by decide) V (line_isotropic v) (by simpa [V] using finrank_span_singleton (K := ZMod 2) hv)
  have hL : L ≤ (symplecticForm 2).orthogonal V := hsum ▸ le_sup_right
  let i : Fin 1 := 0
  have hnot (j : Fin 1 ⊕ Fin 1) : (b j : Space 2) ∉ V := by
    intro hj
    have hz := Submodule.disjoint_def.mp hdis (b j) hj (b j).property
    exact b.ne_zero j (Subtype.ext hz)
  exact ⟨hdim, b (.inl i), hL (b (.inl i)).property, b (.inr i), hL (b (.inr i)).property,
    hnot _, hnot _, hb.inl_inr_self i⟩

-- With one generator on one qubit there are no logical pairs left.
example (v : Space 1) (hv : v ≠ 0) :
    (symplecticForm 1).orthogonal (span (ZMod 2) {v}) = span (ZMod 2) {v} := by
  let V := span (ZMod 2) {v}
  obtain ⟨hle, hd, -⟩ := exists_logical_symplectic_pairs (n := 1) (k := 0) (by decide) V
    (line_isotropic v) (by simpa [V] using finrank_span_singleton (K := ZMod 2) hv)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [hd, show finrank (ZMod 2) V = 1 from finrank_span_singleton hv])).symm
