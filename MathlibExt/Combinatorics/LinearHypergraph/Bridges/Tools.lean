/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.Tools
public import MathlibExt.Combinatorics.LinearHypergraph.UniformEmbedding

/-!
# Section 4 statements from the proved embedding lemma

This file derives `Lemma44Statement` and `Lemma44ExactStatement`, the two forms of Lemma 4.4 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), from the construction in
`LinearHypergraph.UniformEmbedding`, and restates (2.2).

## Main results

* `eq_2_2 : Eq22Statement`.
* `lemma_4_4 : Lemma44Statement`.
* `lemma_4_4_exact : Lemma44ExactStatement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **(2.2)** (Kang–Kelly–Kühn–Methuku–Osthus): `Eq22Statement` holds. -/
theorem eq_2_2 : Eq22Statement := eq22

/-- **Lemma 4.4, exact-degree variant**: `Lemma44ExactStatement` holds. -/
theorem lemma_4_4_exact : Lemma44ExactStatement := by
  intro r hr D hD V _ _ ι _ E s hlin hcard hΔ
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdeg, hinj, htr, hrest, hcardW⟩ :=
    UniformEmbedding.lemma44Statement_holds r hr D hD E s hlin hcard hΔ
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdeg, hinj,
    fun i hi => ⟨(htr i hi).1, fun v => ?_⟩, hrest, ?_⟩
  · rw [← (htr i hi).2]
    simp [UErestrict]
  · exact_mod_cast hcardW

/-- **Lemma 4.4** (Kang–Kelly–Kühn–Methuku–Osthus): `Lemma44Statement` holds; the proof
shows that $C \ge 1$ and $D \ge 4r$ suffice, for every $N$. -/
theorem lemma_4_4 : Lemma44Statement := by
  intro r hr
  have hev : ∀ᶠ p : ℕ × ℝ × ℝ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.1 ∧ (4 * r : ℝ) ≤ p.2.2 :=
    Eventually.prod_inr ((eventually_ge_atTop 1).prod_mk (eventually_ge_atTop _)) _
  filter_upwards [hev] with p hp V _ _ hV ι _ E s hlin hcard hΔ
  classical
  obtain ⟨hC, hD⟩ := hp
  have hD0 : 0 ≤ p.2.2 := by
    have : (0 : ℝ) ≤ 4 * r := by positivity
    linarith
  have hD'le : (⌊p.2.2⌋₊ : ℝ) ≤ p.2.2 := Nat.floor_le hD0
  have hD'gt : p.2.2 - 1 < ⌊p.2.2⌋₊ := Nat.sub_one_lt_floor p.2.2
  have hrD' : 4 * r ≤ ⌊p.2.2⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hΔ' : ∀ v, mdegree E s v ≤ ⌊p.2.2⌋₊ := fun v => Nat.le_floor (hΔ v)
  obtain ⟨τ, hτdef⟩ : ∃ τ : V → ℕ, ∀ v, τ v =
      if p.2.2 - p.2.1 ≤ (mdegree E s v : ℝ) then mdegree E s v else ⌊p.2.2⌋₊ :=
    ⟨_, fun _ => rfl⟩
  have hτ : ∀ v, mdegree E s v ≤ τ v := by
    intro v
    rw [hτdef]
    split_ifs
    · exact le_rfl
    · exact hΔ' v
  have hτD : ∀ v, τ v ≤ ⌊p.2.2⌋₊ := by
    intro v
    rw [hτdef]
    split_ifs
    · exact hΔ' v
    · exact le_rfl
  have hτC : ∀ v, p.2.2 - p.2.1 ≤ (τ v : ℝ) ∧ (τ v : ℝ) ≤ p.2.2 := by
    intro v
    rw [hτdef]
    split_ifs with h
    · exact ⟨h, hΔ v⟩
    · exact ⟨by linarith, hD'le⟩
  obtain ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hdegV, hdeg, hinj, htr, hrest, hcardW⟩ :=
    UniformEmbedding.exists_uniform_embedding_of_target r (by omega) ⌊p.2.2⌋₊ (by omega) E s hlin
      (fun i hi => ⟨card_pos.2 (hcard i hi).1, (hcard i hi).2⟩) τ hτ hτD
  refine ⟨W, hW, hWd, emb, Hu, tr, hlinU, hunif, hinj,
    fun i hi => ⟨(htr i hi).1, fun v => ?_⟩, hrest, fun w => ?_, fun v hv => ?_, ?_⟩
  · rw [← (htr i hi).2]
    simp [UErestrict]
  · rcases hdeg w with h | ⟨v, h⟩
    · rw [h]
      exact ⟨by linarith, hD'le⟩
    · rw [h]
      exact hτC v
  · rw [hdegV v, hτdef]
    simp [hv]
  · have hs := UniformEmbedding.card_le_card_mul_of_mdegree_le E s
      (fun i hi => card_pos.2 (hcard i hi).1) hΔ'
    have hmax : max r ⌊p.2.2⌋₊ = ⌊p.2.2⌋₊ := max_eq_right (by omega)
    rw [hmax] at hcardW
    have hN : Fintype.card W ≤ r * (r - 1) ^ 2 * ⌊p.2.2⌋₊ ^ 3 * Fintype.card V := by
      generalize ⌊p.2.2⌋₊ = D at hcardW hs hrD'
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      rw [show m + 2 - 1 = m + 1 by omega]
      set N := Fintype.card V
      have hkey : 2 * D * (1 + (m + 2) * D) ≤ (m + 1) ^ 2 * D ^ 3 := by
        have h1 : D ^ 3 ≤ (m + 1) ^ 2 * D ^ 3 :=
          Nat.le_mul_of_pos_left _ (by positivity)
        have h2 : 4 * (m + 2) * D ^ 2 ≤ D ^ 3 := by
          calc 4 * (m + 2) * D ^ 2 ≤ D * D ^ 2 := Nat.mul_le_mul_right _ hrD'
            _ = D ^ 3 := by ring
        have h3 : D ≤ (m + 2) * D ^ 2 := by nlinarith
        nlinarith
      calc Fintype.card W ≤ (N + (m + 2) * #s) * ((m + 2) * (2 * D)) := hcardW
        _ ≤ (N + (m + 2) * (N * D)) * ((m + 2) * (2 * D)) := by gcongr
        _ = (m + 2) * N * (2 * D * (1 + (m + 2) * D)) := by ring
        _ ≤ (m + 2) * N * ((m + 1) ^ 2 * D ^ 3) := by gcongr
        _ = (m + 2) * (m + 1) ^ 2 * D ^ 3 * N := by ring
    have hcast : (Fintype.card W : ℝ) ≤
        ((r * (r - 1) ^ 2 * ⌊p.2.2⌋₊ ^ 3 * Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast hN
    rw [hV] at hcast
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at hcast
    refine hcast.trans ?_
    gcongr

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
