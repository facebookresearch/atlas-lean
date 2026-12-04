/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.CodonUsageEntropyDeficit

/-!
# Tests for the entropy deficit of codon usage

Three codons `0, 1, 2`: codons `0` and `1` encode one amino acid and codon `2` another, so `α`
has the atoms `{0, 1}` and `{2}`, and `β` is the discrete partition `⊥` into single codons. The
amino-acid distribution is `q = (3/4, 1/4)`. The tests evaluate the definitions directly, then
apply `entropyDeficit_eq_klDiv` to the uniform extension, to an extension that uses one codon per
amino acid, and to the case `β = α`.
-/

open Finset Real
open Domains.Biology.Omics.CodonUsageEntropyDeficit entropyDeficit
open Chemistry.FiniteEnsembles (shannonEntropy)

namespace DomainsTest.Biology.Omics.CodonUsageEntropyDeficit

/-- Codons `0` and `1` encode one amino acid, codon `2` another. -/
def aminoAcids : Finpartition (univ : Finset (Fin 3)) :=
  Finpartition.ofExistsUnique {{0, 1}, {2}} (by decide) (by unfold ExistsUnique; decide)
    (by decide)

/-- The discrete partition into single codons. -/
abbrev codons : Finpartition (univ : Finset (Fin 3)) := ⊥

theorem codons_le_aminoAcids : codons ≤ aminoAcids := bot_le

/-- The amino acid of codons `0` and `1`. -/
def A₁ : aminoAcids.parts := ⟨{0, 1}, by decide⟩
/-- The amino acid of codon `2`. -/
def A₂ : aminoAcids.parts := ⟨{2}, by decide⟩

/-- The codon `0`. -/
def B₀ : codons.parts := ⟨{0}, by decide⟩
/-- The codon `1`. -/
def B₁ : codons.parts := ⟨{1}, by decide⟩
/-- The codon `2`. -/
def B₂ : codons.parts := ⟨{2}, by decide⟩

theorem eq_A₁_or_eq_A₂ (A : aminoAcids.parts) : A = A₁ ∨ A = A₂ := by
  revert A
  decide

theorem univ_aminoAcids : (univ : Finset aminoAcids.parts) = {A₁, A₂} := by decide

theorem filter_A₁ : (univ.filter fun B : codons.parts => B.1 ⊆ A₁.1) = {B₀, B₁} := by decide

theorem filter_A₂ : (univ.filter fun B : codons.parts => B.1 ⊆ A₂.1) = {B₂} := by decide

/-! ### The number of atoms of `β` inside an atom of `α` -/

theorem atomCount_A₁ : atomCount codons A₁.1 = 2 := by decide

theorem atomCount_A₂ : atomCount codons A₂.1 = 1 := by decide

example : atomCount aminoAcids A₁.1 = 1 := by decide

-- A coarser `β` whose atom `{0, 1}` is not a single codon: `{0, 1, 2}` contains two of its atoms.
example : atomCount (Finpartition.ofExistsUnique ({{0, 1}, {2}, {3}} : Finset (Finset (Fin 4)))
    (s := univ) (by decide) (by unfold ExistsUnique; decide) (by decide)) {0, 1, 2} = 2 := by
  decide

/-! ### The amino-acid distribution `q = (3/4, 1/4)` -/

/-- The amino-acid distribution: `3/4` for the amino acid of codons `0, 1`, `1/4` for codon `2`. -/
noncomputable def q (A : aminoAcids.parts) : ℝ := if (0 : Fin 3) ∈ A.1 then 3 / 4 else 1 / 4

theorem q_A₁ : q A₁ = 3 / 4 := by simp [q, A₁]

theorem q_A₂ : q A₂ = 1 / 4 := by simp [q, A₂]

theorem q_pos (A : aminoAcids.parts) : 0 < q A := by
  unfold q
  split_ifs <;> norm_num

theorem sum_q : ∑ A, q A = 1 := by
  rw [univ_aminoAcids, sum_pair (by decide), q_A₁, q_A₂]
  norm_num

/-! ### The uniform extension, from its definition -/

example : uniformExtension aminoAcids codons q B₀ = 3 / 8 := by
  rw [uniformExtension, show (univ.filter fun A : aminoAcids.parts => B₀.1 ⊆ A.1) = {A₁} by decide,
    sum_singleton, q_A₁, atomCount_A₁]
  norm_num

example : uniformExtension aminoAcids codons q B₂ = 1 / 4 := by
  rw [uniformExtension, show (univ.filter fun A : aminoAcids.parts => B₂.1 ⊆ A.1) = {A₂} by decide,
    sum_singleton, q_A₂, atomCount_A₂]
  norm_num

/-! ### The theorem on the codon example -/

/-- One codon per amino acid: codon `0` carries `3/4`, codon `1` is unused, codon `2` carries
`1/4`. -/
noncomputable def rOne (B : codons.parts) : ℝ :=
  if B.1 = {0} then 3 / 4 else if B.1 = {1} then 0 else 1 / 4

theorem rOne_B₀ : rOne B₀ = 3 / 4 := by simp [rOne, B₀]

theorem rOne_B₁ : rOne B₁ = 0 := by simp [rOne, B₁]

theorem rOne_B₂ : rOne B₂ = 1 / 4 := by simp [rOne, B₂]

theorem rOne_nonneg (B : codons.parts) : 0 ≤ rOne B := by
  unfold rOne
  split_ifs <;> norm_num

theorem rOne_extends (A : aminoAcids.parts) : ∑ B with B.1 ⊆ A.1, rOne B = q A := by
  rcases eq_A₁_or_eq_A₂ A with rfl | rfl
  · rw [filter_A₁, sum_pair (by decide), rOne_B₀, rOne_B₁, q_A₁]
    norm_num
  · rw [filter_A₂, sum_singleton, rOne_B₂, q_A₂]

-- With one codon per amino acid the deficit attains `∑_A q_A * log N^β(A) = (3/4) * log 2`.
example : entropyDeficit aminoAcids codons q rOne = 3 / 4 * log 2 := by
  have h := entropyDeficit_eq_klDiv aminoAcids codons codons_le_aminoAcids q q_pos sum_q
  have htop := ((h.2.2.2.2 rOne rOne_nonneg rOne_extends).2.2.2.2.2.2.1).mpr <| by
    intro A
    rcases eq_A₁_or_eq_A₂ A with rfl | rfl
    · refine ⟨B₀, ⟨by decide, by rw [rOne_B₀]; norm_num⟩, fun B hB => ?_⟩
      have hB' : B ∈ ({B₀, B₁} : Finset codons.parts) := by
        rw [← filter_A₁]
        exact mem_filter.mpr ⟨mem_univ _, hB.1⟩
      rcases mem_insert.mp hB' with h | h
      · exact h
      · rw [mem_singleton.mp h, rOne_B₁] at hB
        exact absurd hB.2 (lt_irrefl 0)
    · refine ⟨B₂, ⟨by decide, by rw [rOne_B₂]; norm_num⟩, fun B hB => ?_⟩
      have hB' : B ∈ ({B₂} : Finset codons.parts) := by
        rw [← filter_A₂]
        exact mem_filter.mpr ⟨mem_univ _, hB.1⟩
      exact mem_singleton.mp hB'
  rw [htop, univ_aminoAcids, sum_pair (by decide), q_A₁, q_A₂, atomCount_A₁, atomCount_A₂]
  norm_num

-- The uniform extension has deficit `0`.
example : entropyDeficit aminoAcids codons q (uniformExtension aminoAcids codons q) = 0 := by
  have h := entropyDeficit_eq_klDiv aminoAcids codons codons_le_aminoAcids q q_pos sum_q
  refine ((h.2.2.2.2 _ (fun B => (h.2.1 B).le) h.2.2.1).2.2.2.2.2.1).mpr fun A B B' hB hB' => ?_
  rw [h.1 A B hB, h.1 A B' hB']

/-! ### No strict refinement: `β = α` -/

theorem subset_iff_eq (A B : aminoAcids.parts) : B.1 ⊆ A.1 ↔ B = A := by
  revert A B
  decide

-- With `β = α`, `q` extends itself and has deficit `0`.
example : entropyDeficit aminoAcids aminoAcids q q = 0 := by
  have h := entropyDeficit_eq_klDiv aminoAcids aminoAcids le_rfl q q_pos sum_q
  have hext (A : aminoAcids.parts) : ∑ B with B.1 ⊆ A.1, q B = q A := by
    rw [show (univ.filter fun B : aminoAcids.parts => B.1 ⊆ A.1) = {A} by
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_singleton, subset_iff_eq], sum_singleton]
  refine ((h.2.2.2.2 q (fun A => (q_pos A).le) hext).2.2.2.2.2.1).mpr fun A B B' hB hB' => ?_
  rw [(subset_iff_eq A B).mp hB, (subset_iff_eq A B').mp hB']

end DomainsTest.Biology.Omics.CodonUsageEntropyDeficit
