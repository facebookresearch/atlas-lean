/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SparsePatternBlocks
import Mathlib.Combinatorics.Hall.Finite

/-!
# The structural determinant and its homeostasis blocks

Symbolic entries are independent variables, not the numerical derivatives at one
particular equilibrium. A matching of nonzero positions makes the structural determinant
nonzero. Moving a matching onto the diagonal then separates the strongly connected
components. Independent row and column permutations can contribute a sign.
-/

@[expose] public section

open Matrix Finset Relation MetaMathlibExt.Matrix
open scoped BigOperators

namespace InputOutputNetwork

private theorem exits_of_reachable {ι : Type*} {r : ι → ι → Prop} {a b : ι}
    (h : ReflTransGen r a b) (s : Finset ι) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ u ∈ s, ∃ v ∉ s, r u v := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail u v _ huv ih =>
    by_cases hu : u ∈ s
    · exact ⟨u, hu, v, hb, huv⟩
    · exact ih hu

/-- If the input reaches the output and all regulatory self-couplings are permitted, the symbolic
homeostasis determinant is not the zero polynomial. In particular this applies to a core
network. Self-couplings need only be available in the pattern, not nonzero at equilibrium.

Sources: Lin, Antoneli and Wang, §2.1, immediately after Definition 2.5, citing Madeira
and Antoneli, Appendix B. The weaker reachability hypothesis follows here by Hall's theorem. -/
theorem core_homeostasis_det_ne_zero {n : ℕ} (edge : Fin (n + 2) → Fin (n + 2) → Prop)
    (loops : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) → edge i i)
    (path : ReflTransGen edge 0 (Fin.last (n + 1))) :
    (patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)).det ≠ 0 := by
  classical
  let N (j : Fin (n + 1)) := univ.filter (fun i : Fin (n + 1) ↦ edge j.castSucc i.succ)
  apply (pattern_det_ne_zero_iff _).2
  suffices hall : ∀ s : Finset (Fin (n + 1)), s.card ≤ (s.biUnion N).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).1 hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun j ↦ (mem_filter.mp (h j)).2⟩
  intro s
  let C := s.image Fin.castSucc
  let B := (s.biUnion N).image Fin.succ
  have hmem {u v} (hu : u ∈ C) (hv : v ≠ 0) (he : edge u v) : v ∈ B := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hv
    exact mem_image.mpr ⟨i, mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, he⟩⟩, rfl⟩
  have hlast {v} (hv : v ∈ C) : v ≠ Fin.last (n + 1) := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (Fin.castSucc_lt_last j).ne
  have hCB : C.card ≤ B.card := by
    by_cases h0 : 0 ∈ C
    · obtain ⟨u, hu, v, hv, huv⟩ := exits_of_reachable path C h0 (fun hv ↦ hlast hv rfl)
      have hv0 : v ≠ 0 := fun e ↦ hv (e.symm ▸ h0)
      have hvB := hmem hu hv0 huv
      have hsub : insert v (C.erase 0) ⊆ B := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hvB
        · exact hmem (mem_erase.mp hz).2 (mem_erase.mp hz).1 (loops z (mem_erase.mp hz).1
            (hlast (mem_erase.mp hz).2))
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (fun h ↦ hv (mem_of_mem_erase h)), card_erase_add_one h0] at hcard
      exact hcard
    · apply card_le_card
      intro z hz
      have hz0 := ne_of_mem_of_not_mem hz h0
      exact hmem hz hz0 (loops z hz0 (hlast hz))
  simpa only [C, B, card_image_of_injective _ (Fin.castSucc_injective _),
    card_image_of_injective _ (Fin.succ_injective _)] using hCB

/-- The subnetwork of a block consists of the row and column nodes of its nonzero entries
and, between distinct such nodes, exactly the corresponding column-to-row arrows.
The pair records its vertex set and its arrow relation, in that order.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.6, Definition 1.14. -/
def blockSubnetwork {ι V κ : Type*} (row col : ι → V) (allowed : ι → ι → Prop)
    (b : ι → κ) (k : κ) : Set V × (V → V → Prop) :=
  ({v | ∃ i j, b i = k ∧ b j = k ∧ allowed i j ∧ (v = row i ∨ v = col j)},
   fun u v ↦ u ≠ v ∧ ∃ i j, b i = k ∧ b j = k ∧ allowed i j ∧ u = col j ∧ v = row i)

/-- Each block of size `d` has either `d` self-couplings (appendage) or `d − 1`
(structural). Rows omit the input; every column node except the input has its self-coupling,
whose row block is no later than its column block in an upper triangular ordering.
The number of self-couplings is the cardinality of the intersection of its row and column
node sets. The statement uses `s + 1 = d`, avoiding truncated subtraction for an empty block.

Sources: Wang, Huang, Antoneli and Golubitsky, Definition 1.13 and Theorem 4.4. -/
theorem block_selfCoupling_dichotomy {ι V κ : Type*} [Fintype ι] [DecidableEq V] [LinearOrder κ]
    (row col : ι ↪ V) (input : V) (b : ι → κ) (k : κ)
    (hrow : ∀ i, row i ≠ input) (hself : ∀ j, col j ≠ input → ∃ i, row i = col j ∧ b i ≤ b j) :
    let S := univ.filter (fun i ↦ b i = k)
    let count := ((S.image row) ∩ (S.image col)).card
    count = S.card ∨ count + 1 = S.card := by
  classical
  let S := univ.filter (fun i ↦ b i = k)
  let P := univ.filter (fun i ↦ b i ≤ k)
  have hcard : (P.image row).card = (P.image col).card :=
    (card_image_of_injective P row.injective).trans (card_image_of_injective P col.injective).symm
  have hle : (P.image col \ P.image row) ⊆ {input} := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    by_contra hn
    obtain ⟨i, he, hbi⟩ := hself j (by simpa using hn)
    exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i, mem_filter.mpr
      ⟨mem_univ _, hbi.trans (mem_filter.mp hj).2⟩, he⟩)
  have hsub : S.image row \ S.image col ⊆ P.image row \ P.image col := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    have hki := (mem_filter.mp hi).2
    apply mem_sdiff.mpr
    refine ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hki.le⟩, rfl⟩, ?_⟩
    rintro hc
    obtain ⟨j, hj, he⟩ := mem_image.mp hc
    by_cases hinput : col j = input
    · exact (hrow i (he.symm.trans hinput)).elim
    · obtain ⟨a, ha, hba⟩ := hself j hinput
      have heq := row.injective (ha.trans he)
      subst a
      exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_univ _, le_antisymm (mem_filter.mp hj).2 (hki ▸ hba)⟩, he⟩)
  have hdiff : (S.image row \ S.image col).card ≤ 1 := by
    apply (card_le_card hsub).trans
    rw [card_sdiff_comm hcard]
    simpa using card_le_card hle
  have h := card_sdiff_add_card_inter (S.image row) (S.image col)
  rw [card_image_of_injective _ row.injective] at h
  change (S.image row ∩ S.image col).card = S.card ∨ (S.image row ∩ S.image col).card + 1 = S.card
  omega

/-- In the actual input–regulators–output indexing, the number of self-couplings in a
matched symbolic diagonal block equals its size or its size minus one. In the second case
the missing row and missing column account for its two distinct endpoints.

Sources: Wang, Huang, Antoneli and Golubitsky, Definition 1.13 and Theorem 4.4. -/
theorem homeostasisBlock_classes {n : ℕ} (edge : Fin (n + 2) → Fin (n + 2) → Prop)
    (loops : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) → edge i i)
    (σ : Equiv.Perm (Fin (n + 1))) (k : LinearExtension (Finset _)) :
    let H := patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)
    let b := blockLabel (H.submatrix σ id)
    let S := univ.filter (fun i ↦ b i = k)
    let count := (S.image (fun i ↦ (σ i).succ) ∩ S.image Fin.castSucc).card
    count = S.card ∨ count + 1 = S.card := by
  classical
  let A := (patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)).submatrix σ id
  let row := σ.toEmbedding.trans (Fin.succEmb (n + 1))
  apply block_selfCoupling_dichotomy row Fin.castSuccEmb 0 (blockLabel A) k
    (fun i ↦ Fin.succ_ne_zero (σ i))
  intro j hj
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero hj
  refine ⟨σ.symm a, by simpa [row] using ha, ?_⟩
  apply le_of_not_gt
  intro h
  have hz := blockTriangular_blockLabel A h
  change patternMatrix (fun u v : Fin (n + 1) ↦ edge v.castSucc u.succ) (σ (σ.symm a)) j = 0 at hz
  have hloop := loops j.castSucc hj (Fin.castSucc_lt_last j).ne
  simp [patternMatrix, ha, hloop] at hz

end InputOutputNetwork
