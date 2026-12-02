/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RookParityFive
import all MathlibExt.Combinatorics.Enumerative.Partition.RookParityFive
import all MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition

/-!
# Parity of partitions with max-rook number four

Transposition pairs the nonsymmetric diagrams. Above size sixteen a self-conjugate diagram of
rook number four has Durfee side two or three, and its arms determine its contribution.
-/

namespace MetaMathlibExt
namespace maxRookPartitionCount_four_mod_two

open Finset YoungDiagram
open maxRookPartitionCount_three_genFun (hasStaircase le_rook_iff_staircase)
open maxRookPartitionCount_five_mod_two (shape shape_injective exists_shape shape_transpose
  rowLen_shape card_shape shape_congr)

private abbrev FixedDiagram := RookParity.FixedDiagram 4

private theorem rook_four (μ : YoungDiagram) (hm : μ.transpose = μ) :
    boardMaxRookNumber μ.cells = 4 ↔
      (4 ≤ μ.rowLen 0 ∧ 3 ≤ μ.rowLen 1) ∧
        ¬(5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2) := by
  have swap (i j : ℕ) : (j, i) ∈ μ → (i, j) ∈ μ := by
    intro h
    rw [← hm, mem_transpose]
    exact h
  have h4 : hasStaircase 4 μ ↔ 4 ≤ μ.rowLen 0 ∧ 3 ≤ μ.rowLen 1 := by
    constructor
    · intro h
      exact ⟨mem_iff_lt_rowLen.mp (h 0 3 rfl), mem_iff_lt_rowLen.mp (h 1 2 rfl)⟩
    · rintro ⟨h0, h1⟩ i j hij
      have small (a b : ℕ) (hab : a ≤ b) (hs : a + b + 1 = 4) : (a, b) ∈ μ := by
        apply mem_iff_lt_rowLen.mpr
        have ha : a = 0 ∨ a = 1 := by omega
        rcases ha with rfl | rfl <;> omega
      exact if h : i ≤ j then small i j h hij else swap i j (small j i (by omega) (by omega))
  have h5 : hasStaircase 5 μ ↔ 5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 := by
    constructor
    · intro h
      exact ⟨mem_iff_lt_rowLen.mp (h 0 4 rfl), mem_iff_lt_rowLen.mp (h 1 3 rfl),
        mem_iff_lt_rowLen.mp (h 2 2 rfl)⟩
    · rintro ⟨h0, h1, h2⟩ i j hij
      have small (a b : ℕ) (hab : a ≤ b) (hs : a + b + 1 = 5) : (a, b) ∈ μ := by
        apply mem_iff_lt_rowLen.mpr
        have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        rcases ha with rfl | rfl | rfl <;> omega
      exact if h : i ≤ j then small i j h hij else swap i j (small j i (by omega) (by omega))
  rw [show boardMaxRookNumber μ.cells = 4 ↔ 4 ≤ boardMaxRookNumber μ.cells ∧
    ¬5 ≤ boardMaxRookNumber μ.cells by omega, le_rook_iff_staircase, le_rook_iff_staircase, h4, h5]

private theorem rook_shape_two (a b : ℕ) (hl : [a, b].SortedGE) :
    boardMaxRookNumber (shape [a, b] hl).cells = 4 ↔ 2 ≤ a ∧ 1 ≤ b := by
  have hmiss : (2, 2) ∉ shape [a, b] hl := by
    rw [maxRookPartitionCount_five_mod_two.mem_shape]
    simp
  have h2 : (shape [a, b] hl).rowLen 2 ≤ 2 := by
    by_contra! hh
    exact hmiss (mem_iff_lt_rowLen.mpr hh)
  rw [rook_four _ (shape_transpose _ _), rowLen_shape (show 0 < [a, b].length by simp),
    rowLen_shape (show 1 < [a, b].length by simp)]
  simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ]
  omega

private theorem rook_shape_three (a b c : ℕ) (hl : [a, b, c].SortedGE) :
    boardMaxRookNumber (shape [a, b, c] hl).cells = 4 ↔ 1 ≤ a ∧ ¬(2 ≤ a ∧ 1 ≤ b) := by
  rw [rook_four _ (shape_transpose _ _), rowLen_shape (show 0 < [a, b, c].length by simp),
    rowLen_shape (show 1 < [a, b, c].length by simp),
    rowLen_shape (show 2 < [a, b, c].length by simp)]
  simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ]
  omega

private theorem exists_rankFour_shape {μ : YoungDiagram} (hsymm : μ.transpose = μ)
    (hrook : boardMaxRookNumber μ.cells = 4) (hcard : 16 < μ.card) :
    ∃ (l : List ℕ) (hl : l.SortedGE), (l.length = 2 ∨ l.length = 3) ∧ shape l hl = μ := by
  obtain ⟨h₄, h₅⟩ := (rook_four μ hsymm).mp hrook
  have hmiss : (3, 3) ∉ μ := by
    intro h
    have hr : 4 ≤ μ.rowLen 3 := mem_iff_lt_rowLen.mp h
    have hw : μ.rowLen 0 ≤ 4 := by
      have h1 := μ.rowLen_anti 1 3 (by decide)
      have h2 := μ.rowLen_anti 2 3 (by decide)
      omega
    have hsub : μ.cells ⊆ range 4 ×ˢ range 4 := by
      rintro ⟨i, j⟩ hc
      have hm := (mem_cells _).mp hc
      have hm' : (j, i) ∈ μ := by rw [← hsymm, mem_transpose]; exact hm
      have hj := (mem_iff_lt_rowLen.mp hm).trans_le (μ.rowLen_anti 0 i (Nat.zero_le i))
      have hi := (mem_iff_lt_rowLen.mp hm').trans_le (μ.rowLen_anti 0 j (Nat.zero_le j))
      exact mem_product.mpr ⟨mem_range.mpr (hi.trans_le hw), mem_range.mpr (hj.trans_le hw)⟩
    have hle := card_le_card hsub
    simp only [card_product, card_range] at hle
    exact (not_le_of_gt hcard) hle
  by_cases hcore : (2, 2) ∈ μ
  · obtain ⟨l, hl, hlen, he⟩ := exists_shape hsymm 3 (fun i hi ↦
      (mem_iff_lt_rowLen.mp hcore).trans_le (μ.rowLen_anti i 2 (by omega))) hmiss
    exact ⟨l, hl, Or.inr hlen, he⟩
  · obtain ⟨l, hl, hlen, he⟩ := exists_shape hsymm 2 (fun i hi ↦
      (show 2 ≤ μ.rowLen 1 by omega).trans (μ.rowLen_anti i 1 (by omega))) hcore
    exact ⟨l, hl, Or.inl hlen, he⟩

private def mkFixed (l : List ℕ) (hl : l.SortedGE) {n : ℕ}
    (hsize : l.length * l.length + 2 * l.sum = n)
    (hrook : boardMaxRookNumber (shape l hl).cells = 4) : FixedDiagram n :=
  ⟨⟨shape l hl, (card_shape l hl).trans hsize, hrook⟩,
    (RookParity.fixed_iff _).mpr (shape_transpose _ _)⟩

private def evenDiagram (s : ℕ) (hs : 6 < s) (j : Fin (s / 2)) : FixedDiagram (4 + 2 * s) :=
  let a := s - (j.val + 1)
  let b := j.val + 1
  have hab : b ≤ a := by dsimp [a, b]; have := j.isLt; omega
  have h₁ : 2 ≤ a := by dsimp [a]; have := j.isLt; omega
  have h₂ : 1 ≤ b := by dsimp [b]; omega
  have hsort : [a, b].SortedGE := by simp [List.sortedGE_iff_pairwise, hab]
  mkFixed [a, b] hsort (by dsimp [a, b]; have := j.isLt; omega)
    ((rook_shape_two _ _ _).mpr ⟨h₁, h₂⟩)

private theorem card_even (s : ℕ) (hs : 6 < s) : Nat.card (FixedDiagram (4 + 2 * s)) = s / 2 := by
  have hb : Function.Bijective (evenDiagram s hs) := by
    constructor
    · intro i j h
      have he := congrArg (fun z : FixedDiagram (4 + 2 * s) ↦ z.1.1) h
      have hp := shape_injective (l := [s-(i.val + 1), i.val + 1])
        (l' := [s-(j.val + 1), j.val + 1]) rfl he
      apply Fin.ext
      simpa using congrArg (fun z : List ℕ => z.getD 1 0) hp
    · intro z
      obtain ⟨l, hl, hlen, he⟩ := exists_rankFour_shape ((RookParity.fixed_iff _).mp z.2) z.1.2.2
        (by rw [z.1.2.1]; omega)
      have hsize := (card_shape l hl).symm.trans (congrArg YoungDiagram.card he |>.trans z.1.2.1)
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (show l.length = 2 by
        rcases hlen with h | h
        · exact h
        · rw [h] at hsize
          omega)
      have hrook := (rook_shape_two a b hl).mp (he ▸ z.1.2.2)
      have hsorted := hl.pairwise
      simp at hsorted
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hsize
      have hj : b - 1 < s / 2 := by omega
      refine ⟨⟨b - 1, hj⟩, Subtype.ext (Subtype.ext ?_)⟩
      have eq : [s - (b - 1 + 1), b - 1 + 1] = [a, b] := by
        simp only [List.cons.injEq, and_true]
        omega
      exact (shape_congr (hl' := hl) eq).trans he
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_fin]

private theorem card_odd (s : ℕ) (hs : 3 < s) : Nat.card (FixedDiagram (9 + 2 * s)) = 1 := by
  let z₀ : FixedDiagram (9 + 2 * s) := mkFixed [s, 0, 0]
    (by simp [List.sortedGE_iff_pairwise]) (by simp) ((rook_shape_three _ _ _ _).mpr (by omega))
  let _ : Nonempty (FixedDiagram (9 + 2 * s)) := ⟨z₀⟩
  let _ : Subsingleton (FixedDiagram (9 + 2 * s)) := by
    apply subsingleton_of_forall_eq z₀
    intro z
    obtain ⟨l, hl, hlen, he⟩ := exists_rankFour_shape ((RookParity.fixed_iff _).mp z.2) z.1.2.2
      (by rw [z.1.2.1]; omega)
    have hsize := (card_shape l hl).symm.trans (congrArg YoungDiagram.card he |>.trans z.1.2.1)
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (show l.length = 3 by
      rcases hlen with h | h
      · rw [h] at hsize
        omega
      · exact h)
    have hrook := (rook_shape_three a b c hl).mp (he ▸ z.1.2.2)
    have hsorted := hl.pairwise
    simp at hsorted
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hsize
    obtain ⟨rfl, rfl, rfl⟩ : a = s ∧ b = 0 ∧ c = 0 := by omega
    exact Subtype.ext (Subtype.ext he.symm)
  exact Nat.card_unique

end maxRookPartitionCount_four_mod_two

/-- **Parity of the number of partitions with max-rook number 4.** Let $R_4(n)$ be the number of
partitions of $n$ with max-rook number $4$. For every natural number $n > 16$, $R_4(n)$ is even if
$n \equiv 4 \pmod 8$ or $n \equiv 6 \pmod 8$, and odd otherwise.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 11
(`jis-2026-26.2.6-thm-11`). -/
public theorem maxRookPartitionCount_four_mod_two (n : ℕ) (hn : 16 < n) :
    maxRookPartitionCount 4 n % 2 = if n % 8 = 4 ∨ n % 8 = 6 then 0 else 1 := by
  have h := RookParity.count_modEq_fixed 4 n
  change maxRookPartitionCount 4 n % 2 = _ % 2 at h
  rw [h]
  by_cases heven : n % 2 = 0
  · have he : n = 4 + 2 * ((n - 4) / 2) := by omega
    have hc := maxRookPartitionCount_four_mod_two.card_even ((n - 4) / 2) (by omega)
    rw [← he] at hc
    rw [hc, Nat.div_div_eq_div_mul]
    split <;> omega
  · have he : n = 9 + 2 * ((n - 9) / 2) := by omega
    have hc := maxRookPartitionCount_four_mod_two.card_odd ((n - 9) / 2) (by omega)
    rw [← he] at hc
    rw [hc]
    split <;> omega

end MetaMathlibExt
