/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RookNumberFactorization
import Mathlib.Data.Finset.Max

/-!
# Structural lemmas for the cancellation blocks of weighted file placements

The blocks used in Kenny Barrese, *Weighted File Placements on Singleton Boards*,
INTEGERS 24 (2024), Article A58, Section 4, preserve the number of cells in every
level. These lemmas supply the partition bookkeeping needed to pass from
cancellation on one block to cancellation over all non-rook file placements.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem file_cols_inj {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
  exact card_image_iff.mp (mem_filter.mp hF).2

/-- A member of a Barrese block has the same number of cells in each level as
the representative defining that block. -/
theorem filePlacementBlock_level_card {m : ℕ} {b : List ℕ} {F₀ F : Finset (ℕ × ℕ)}
    {l : ℕ} {c₀ : ℕ × ℕ} (hF₀ : F₀ ∈ filePlacements b)
    (hF : F ∈ filePlacementBlock m b F₀ l c₀) (t : ℕ) :
    (F.filter fun c => c.2 / m = t).card = (F₀.filter fun c => c.2 / m = t).card := by
  obtain ⟨hfile, hout, hcols, _⟩ := mem_filter.mp hF
  by_cases ht : t = l
  · subst t
    rw [← card_image_of_injOn ((file_cols_inj hfile).mono (filter_subset _ _)), hcols,
      card_image_of_injOn ((file_cols_inj hF₀).mono (filter_subset _ _))]
  · apply congrArg Finset.card
    ext c
    have he := congrArg (fun s : Finset (ℕ × ℕ) => c ∈ s) hout
    simp only [mem_filter] at he ⊢
    grind

/-- A Barrese block preserves the total number of rooks. -/
theorem filePlacementBlock_card_eq {m : ℕ} {b : List ℕ} {F₀ F : Finset (ℕ × ℕ)}
    {l : ℕ} {c₀ : ℕ × ℕ} (hF₀ : F₀ ∈ filePlacements b)
    (hF : F ∈ filePlacementBlock m b F₀ l c₀) : F.card = F₀.card := by
  have hout := (mem_filter.mp hF).2.1
  have hl := filePlacementBlock_level_card hF₀ hF l
  calc
    F.card = (F.filter fun c => c.2 / m = l).card +
        (F.filter fun c => c.2 / m ≠ l).card :=
      (card_filter_add_card_filter_not (s := F) (fun c : ℕ × ℕ => c.2 / m = l)).symm
    _ = (F₀.filter fun c => c.2 / m = l).card +
        (F₀.filter fun c => c.2 / m ≠ l).card := by rw [hl, hout]
    _ = F₀.card :=
      card_filter_add_card_filter_not (s := F₀) (fun c : ℕ × ℕ => c.2 / m = l)

/-- The choice of a level with minimal nontrivial occupancy, breaking ties by
height, and of its leftmost cell is unique for a file placement. -/
theorem IsChosenLevelAndLeftmost.unique {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) {l l' : ℕ} {c c' : ℕ × ℕ}
    (h : IsChosenLevelAndLeftmost m F l c)
    (h' : IsChosenLevelAndLeftmost m F l' c') : l = l' ∧ c = c' := by
  obtain ⟨htwo, hmin, hc, hcl, hleft⟩ := h
  obtain ⟨htwo', hmin', hc', hcl', hleft'⟩ := h'
  have hl := hmin l' htwo'
  have hl' := hmin' l htwo
  have he : l = l' := by omega
  refine ⟨he, file_cols_inj hF hc hc' ?_⟩
  exact Nat.le_antisymm (hleft c' hc' (hcl'.trans he.symm))
    (hleft' c hc (hcl.trans he))

/-- Every non-rook file placement has the canonical level and leftmost cell
described in Section 4 of Barrese's paper. -/
theorem exists_chosenLevelAndLeftmost {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) (hnot : F ∉ levelRookPlacements m b) :
    ∃ l c, IsChosenLevelAndLeftmost m F l c := by
  classical
  have hnotinj : ¬ Set.InjOn (fun c : ℕ × ℕ => c.2 / m) (F : Set (ℕ × ℕ)) := by
    intro hi
    exact hnot (mem_filter.mpr ⟨hF, card_image_of_injOn hi⟩)
  simp only [Set.InjOn, not_forall] at hnotinj
  obtain ⟨a, ha, d, hd, he, hne⟩ := hnotinj
  have hpair : ({a, d} : Finset (ℕ × ℕ)) ⊆ F.filter fun c => c.2 / m = a.2 / m := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact mem_filter.mpr ⟨ha, rfl⟩
    · rw [mem_singleton.mp hc]
      exact mem_filter.mpr ⟨hd, he.symm⟩
  have hex : ∃ n, 2 ≤ n ∧ ∃ l, (F.filter fun c => c.2 / m = l).card = n := by
    refine ⟨_, ?_, a.2 / m, rfl⟩
    have hc := card_le_card hpair
    rwa [card_pair hne] at hc
  let n := Nat.find hex
  obtain ⟨hn, hl⟩ := Nat.find_spec hex
  let l := Nat.find hl
  have hlcard : (F.filter fun c => c.2 / m = l).card = n := Nat.find_spec hl
  have hlevel : (F.filter fun c => c.2 / m = l).Nonempty := by
    rw [← card_pos, hlcard]
    omega
  let C := (F.filter fun c => c.2 / m = l).image Prod.fst
  have hC : C.Nonempty := hlevel.image _
  obtain ⟨c, hc, hcm⟩ := mem_image.mp (min'_mem C hC)
  obtain ⟨hcF, hcl⟩ := mem_filter.mp hc
  refine ⟨l, c, ?_⟩
  refine ⟨by omega, ?_, hcF, hcl, ?_⟩
  · intro l' ht
    have hle : n ≤ (F.filter fun c => c.2 / m = l').card :=
      Nat.find_min' hex ⟨ht, l', rfl⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (by omega)
    · refine Or.inr ⟨hlcard.trans heq, ?_⟩
      exact Nat.find_min' hl heq.symm
  · intro d hd hdl
    rw [hcm]
    exact min'_le C _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hd, hdl⟩))

/-- The level and fixed leftmost cell chosen for a representative remain the
chosen level and cell for every member of its block. -/
theorem filePlacementBlock_chosen {m : ℕ} {b : List ℕ} {F₀ F : Finset (ℕ × ℕ)}
    {l : ℕ} {c₀ : ℕ × ℕ} (hF₀ : F₀ ∈ filePlacements b)
    (hF : F ∈ filePlacementBlock m b F₀ l c₀)
    (hl : IsChosenLevelAndLeftmost m F₀ l c₀) :
    IsChosenLevelAndLeftmost m F l c₀ := by
  obtain ⟨htwo, hmin, _, hc₀l, hleft⟩ := hl
  obtain ⟨hfile, _, hcols, hfix⟩ := mem_filter.mp hF
  refine ⟨?_, ?_, hfix, hc₀l, ?_⟩
  · rwa [filePlacementBlock_level_card hF₀ hF]
  · intro t ht
    rw [filePlacementBlock_level_card hF₀ hF] at ht
    simpa only [filePlacementBlock_level_card hF₀ hF] using hmin t ht
  · intro c hc hcl
    have hc' : c.1 ∈ (F₀.filter fun d => d.2 / m = l).image Prod.fst :=
      hcols ▸ mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hc, hcl⟩)
    obtain ⟨d, hd, hdcol⟩ := mem_image.mp hc'
    obtain ⟨hd, hdl⟩ := mem_filter.mp hd
    simpa only [hdcol] using hleft d hd hdl

/-- Choosing another representative inside a fixed Barrese block does not
change that block. -/
theorem filePlacementBlock_eq_of_mem {m : ℕ} {b : List ℕ} {F₀ F : Finset (ℕ × ℕ)}
    {l : ℕ} {c₀ : ℕ × ℕ} (hF : F ∈ filePlacementBlock m b F₀ l c₀) :
    filePlacementBlock m b F l c₀ = filePlacementBlock m b F₀ l c₀ := by
  obtain ⟨_, hout, hcols, _⟩ := mem_filter.mp hF
  simp only [filePlacementBlock, hout, hcols]

private noncomputable def canonicalBlock (m : ℕ) (b : List ℕ) (F : Finset (ℕ × ℕ)) :
    Finset (Finset (ℕ × ℕ)) := by
  classical
  exact if h : ∃ l c, IsChosenLevelAndLeftmost m F l c then
    filePlacementBlock m b F (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else ∅

private theorem canonicalBlock_eq {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) {l : ℕ} {c : ℕ × ℕ}
    (hl : IsChosenLevelAndLeftmost m F l c) :
    canonicalBlock m b F = filePlacementBlock m b F l c := by
  have hex : ∃ l c, IsChosenLevelAndLeftmost m F l c := ⟨l, c, hl⟩
  unfold canonicalBlock
  rw [dite_eq_left hex]
  obtain ⟨he, hc⟩ := IsChosenLevelAndLeftmost.unique hF
    (Classical.choose_spec (Classical.choose_spec hex)) hl
  exact congrArg₂ (filePlacementBlock m b F) he hc

private theorem mem_canonicalBlock_self {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ filePlacements b) (hnot : F ∉ levelRookPlacements m b) :
    F ∈ canonicalBlock m b F := by
  obtain ⟨l, c, hl⟩ := exists_chosenLevelAndLeftmost hF hnot
  rw [canonicalBlock_eq hF hl]
  exact mem_filter.mpr ⟨hF, rfl, rfl, hl.2.2.1⟩

private theorem canonicalBlock_stable {m : ℕ} {b : List ℕ} {F₀ F : Finset (ℕ × ℕ)}
    (hF₀ : F₀ ∈ filePlacements b) (hnot : F₀ ∉ levelRookPlacements m b)
    (hF : F ∈ canonicalBlock m b F₀) :
    canonicalBlock m b F = canonicalBlock m b F₀ := by
  obtain ⟨l, c, hl⟩ := exists_chosenLevelAndLeftmost hF₀ hnot
  rw [canonicalBlock_eq hF₀ hl] at hF ⊢
  have hfile := (mem_filter.mp hF).1
  rw [canonicalBlock_eq hfile (filePlacementBlock_chosen hF₀ hF hl)]
  exact filePlacementBlock_eq_of_mem hF

/-- For `m ≥ 2` on an m-level singleton board, the weights of all file placements of a fixed
size `k` that fail the m-level rook condition sum to zero. This follows by summing the
cancellation identity over the Barrese blocks in their partition. -/
theorem sum_nonrook_filePlacementWeight (m : ℕ) (hm : 2 ≤ m) (b : List ℕ)
    (hb : IsSingletonBoard m b) (k : ℕ) :
    ∑ F ∈ (filePlacements b).filter
      (fun F => F.card = k ∧ F ∉ levelRookPlacements m b), filePlacementWeight m F = 0 := by
  classical
  let S := (filePlacements b).filter
    (fun F => F.card = k ∧ F ∉ levelRookPlacements m b)
  let T := S.image (canonicalBlock m b)
  have hfiber (B : Finset (Finset (ℕ × ℕ))) (hB : B ∈ T) :
      S.filter (fun F => canonicalBlock m b F = B) = B := by
    obtain ⟨F₀, hF₀, rfl⟩ := mem_image.mp hB
    obtain ⟨hfile₀, hk₀, hnot₀⟩ := mem_filter.mp hF₀
    obtain ⟨l, c, hl⟩ := exists_chosenLevelAndLeftmost hfile₀ hnot₀
    ext F
    constructor
    · rintro hF
      obtain ⟨hFS, he⟩ := mem_filter.mp hF
      obtain ⟨hfile, _, hnot⟩ := mem_filter.mp hFS
      exact he ▸ mem_canonicalBlock_self hfile hnot
    · intro hF
      have hblock := hF
      rw [canonicalBlock_eq hfile₀ hl] at hblock
      have hfile := (mem_filter.mp hblock).1
      have hk : F.card = k := (filePlacementBlock_card_eq hfile₀ hblock).trans hk₀
      have hnot : F ∉ levelRookPlacements m b := by
        intro hrook
        have hinj := card_image_iff.mp (mem_filter.mp hrook).2
        have htwo := (filePlacementBlock_chosen hfile₀ hblock hl).1
        have hle : (F.filter fun d => d.2 / m = l).card ≤ 1 := by
          rw [card_le_one]
          intro a ha d hd
          exact hinj (mem_filter.mp ha).1 (mem_filter.mp hd).1
            ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
        omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hfile, hk, hnot⟩,
        canonicalBlock_stable hfile₀ hnot₀ hF⟩
  rw [show (∑ F ∈ S, filePlacementWeight m F) = _ from
    (sum_fiberwise_of_maps_to (g := canonicalBlock m b) (t := T)
      (fun F hF => mem_image_of_mem _ hF) (filePlacementWeight m)).symm]
  apply sum_eq_zero
  intro B hB
  rw [hfiber B hB]
  obtain ⟨F₀, hF₀, rfl⟩ := mem_image.mp hB
  obtain ⟨hfile₀, _, hnot₀⟩ := mem_filter.mp hF₀
  obtain ⟨l, c, hl⟩ := exists_chosenLevelAndLeftmost hfile₀ hnot₀
  rw [canonicalBlock_eq hfile₀ hl]
  exact sum_filePlacementWeight_block m hm b hb F₀ hfile₀ hnot₀ l c hl

private theorem weight_rook {m : ℕ} {b : List ℕ} {F : Finset (ℕ × ℕ)}
    (hF : F ∈ levelRookPlacements m b) : filePlacementWeight m F = 1 := by
  have hinj := card_image_iff.mp (mem_filter.mp hF).2
  unfold filePlacementWeight
  apply prod_eq_one
  intro j hj
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hj
  have hle : (F.filter fun d => d.2 = c.2).card ≤ 1 := by
    rw [card_le_one]
    intro a ha d hd
    apply hinj (mem_filter.mp ha).1 (mem_filter.mp hd).1
    change a.2 / m = d.2 / m
    rw [(mem_filter.mp ha).2, (mem_filter.mp hd).2]
  have hpos : 0 < (F.filter fun d => d.2 = c.2).card :=
    card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩⟩
  have he : (F.filter fun d => d.2 = c.2).card = 1 := by omega
  simp [he, mFallingFactorial]

/-- **Weighted file numbers equal level rook numbers on singleton boards.** Let $m \ge 1$ and let
$B$ be a singleton board for $m$. Then for every $k \in \mathbb{N}$ the $k$-th $m$-weighted file
placement number of $B$ equals its $k$-th $m$-level rook number: $f_{k,m}(B) = r_{k,m}(B)$.

Equivalently, the $m$-weights of the file placements with $k$ cells that are not $m$-level rook
placements sum to $0$. The paper prints the corollary as the polynomial identity
$\sum_k f_{k,m}(B)\, x\downarrow_{n-k,m} = \sum_k r_{k,m}(B)\, x\downarrow_{n-k,m}$, where $n$ is
the number of columns and $x\downarrow_{j,m} = \prod_{i<j} (x - mi)$; it follows by summing, and the
paper derives it from this cancellation for each $k$.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Corollary 6 and the sentence before it (`integers-2024-A58-cor-6`). -/
theorem weightedFileNumber_eq_levelRookNumber_of_singleton (m : ℕ) (hm : 1 ≤ m)
    (b : List ℕ) (hb : IsSingletonBoard m b) (k : ℕ) :
    weightedFileNumber m b k = (levelRookNumber m b k : ℤ) := by
  classical
  rcases hm.eq_or_lt with he | hgt
  · subst m
    exact rookNumber_factorization.weightedFileNumber_one b k
  · have hm₂ : 2 ≤ m := by omega
    let A := (filePlacements b).filter fun F => F.card = k
    have hR : A.filter (fun F => F ∈ levelRookPlacements m b) =
        (levelRookPlacements m b).filter (fun F => F.card = k) := by
      ext F
      simp only [A, levelRookPlacements, mem_filter]
      tauto
    have hN : A.filter (fun F => F ∉ levelRookPlacements m b) =
        (filePlacements b).filter
          (fun F => F.card = k ∧ F ∉ levelRookPlacements m b) := by
      ext F
      simp only [A, mem_filter]
      tauto
    have hsumR : ∑ F ∈ A.filter (fun F => F ∈ levelRookPlacements m b),
        filePlacementWeight m F = (levelRookNumber m b k : ℤ) := by
      rw [hR]
      calc
        _ = ∑ F ∈ (levelRookPlacements m b).filter (fun F => F.card = k), (1 : ℤ) :=
          sum_congr rfl fun F hF => weight_rook (mem_filter.mp hF).1
        _ = _ := by simp [levelRookNumber]
    have hsumN : ∑ F ∈ A.filter (fun F => F ∉ levelRookPlacements m b),
        filePlacementWeight m F = 0 := by
      rw [hN]
      exact sum_nonrook_filePlacementWeight m hm₂ b hb k
    calc
      weightedFileNumber m b k = ∑ F ∈ A, filePlacementWeight m F := rfl
      _ = _ := by
        rw [← sum_filter_add_sum_filter_not A
          (fun F => F ∈ levelRookPlacements m b) (filePlacementWeight m), hsumR, hsumN,
          add_zero]

/-- **Briggs–Remmel factorization on singleton boards.** Let $m \ge 1$ and let
$B = (b_1, \dots, b_n)$ be a singleton board for $m$. Then for every integer $x$,
$$
\sum_{k=0}^{n} r_{k,m}(B)\, x\downarrow_{n-k,m} = \prod_{i=1}^{n} \bigl(x + b_i - m(i-1)\bigr),
$$
where $r_{k,m}(B)$ is the $k$-th $m$-level rook number of $B$ and
$x\downarrow_{k,m} = x(x-m)\cdots(x-(k-1)m)$ is the $m$-falling factorial.

Source: Kenny Barrese, *Weighted File Placements on Singleton Boards*, INTEGERS 24 (2024),
Article A58, Theorem 2 (Briggs and Remmel) (`integers-2024-A58-thm-2`). -/
theorem levelRookNumber_factorization_of_singleton (m : ℕ) (hm : 1 ≤ m)
    (b : List ℕ) (hb : IsSingletonBoard m b) (x : ℤ) :
    ∑ k ∈ range (b.length + 1),
      (levelRookNumber m b k : ℤ) * mFallingFactorial x (b.length - k) m =
      ∏ i ∈ range b.length, (x + b.getD i 0 - m * i) := by
  have h := weightedFileNumber_factorization m hm b hb.1 x
  simpa only [weightedFileNumber_eq_levelRookNumber_of_singleton m hm b hb] using h

end

end MetaMathlibExt
