/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CSLibExt.Computability.Machines.RealExpRAM

/-!
# The ordered interval integral equals its spectral sum

For a finite epoch with populations `P` and duration `t`, the ordered waiting-time
weight `intervalMass` over `m` prescribed mergers equals the spectral sum `spectral`
(Theorem 3, Eq. 4): the integral over ordered jump times, including final survival,
is the partial-fraction sum over the feasible total rates.

The proof first shows the feasible rates strictly decrease along the prescribed
mergers, so all spectral denominators are nonzero, then integrates the spectral sum
term by term. The exponential integral is evaluated by the fundamental theorem of
calculus, and the remaining coefficient identity is Lagrange interpolation of the
constant function `1`.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Theorem 3 (Eq. 4).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open Cslib.Computability
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

/-- The mapped merger pair has two elements. -/
private theorem mapPair_card_aux {k : ℕ} (p : LineagePair k) :
    (p.1.map Fin.valEmbedding).card = 2 := by
  rw [Finset.card_map, p.2]

/-- The minimum of a two-element set of naturals is the minimum of its elements. -/
private theorem pairMin_getD_eq_aux (x y : ℕ) :
    ({x, y} : Finset ℕ).min.getD 0 = min x y := by
  rw [Finset.min_insert, Finset.min_singleton, ← WithTop.coe_min]
  rfl

/-- The maximum of a two-element set of naturals is the maximum of its elements. -/
private theorem pairMax_getD_eq_aux (x y : ℕ) :
    ({x, y} : Finset ℕ).max.getD 0 = max x y := by
  rw [Finset.max_insert, Finset.max_singleton, ← WithBot.coe_max]
  rfl

/-- The minimum of a two-element set lies in the set. -/
private theorem pairMin_getD_mem_aux (s : Finset ℕ) (hs : s.card = 2) :
    s.min.getD 0 ∈ s := by
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
  rw [pairMin_getD_eq_aux]
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact Finset.mem_insert_self x {y}
  · rw [min_eq_right h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)

/-- The maximum of a two-element set lies in the set. -/
private theorem pairMax_getD_mem_aux (s : Finset ℕ) (hs : s.card = 2) :
    s.max.getD 0 ∈ s := by
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hs
  rw [pairMax_getD_eq_aux]
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  · rw [max_eq_left h]
    exact Finset.mem_insert_self x {y}

/-- The minimum of a two-element set is below its maximum. -/
private theorem pairMin_lt_pairMax_aux (s : Finset ℕ) (hs : s.card = 2) :
    s.min.getD 0 < s.max.getD 0 := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  rw [pairMin_getD_eq_aux, pairMax_getD_eq_aux]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    exact h
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    exact h

/-- Mapped pair elements are below the lineage count. -/
private theorem mapPair_mem_lt_aux {k : ℕ} (p : LineagePair k) (a : ℕ)
    (ha : a ∈ p.1.map Fin.valEmbedding) : a < k := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
  exact j.isLt

/-- Before any merger, the blocks are the singleton leaves. -/
private theorem blocksAfter_zero_aux {n : ℕ} (h : RankedHistory n) :
    blocksAfter h 0 = (List.finRange n).map fun j => ({j} : Finset (Fin n)) := by
  simp [blocksAfter]

/-- One merger step merges the two blocks at the pair's positions. -/
private theorem blocksAfter_step_aux {n : ℕ} (h : RankedHistory n) (t : ℕ)
    (ht : t < n - 1) :
    blocksAfter h (t + 1) = mergeBlocks (blocksAfter h t)
      (((h ⟨t, ht⟩).1.map Fin.valEmbedding).min.getD 0)
      (((h ⟨t, ht⟩).1.map Fin.valEmbedding).max.getD 0) := by
  have hstep : blocksAfter h (t + 1) =
      let s : Finset ℕ := (h ⟨t, ht⟩).1.map Fin.valEmbedding
      mergeBlocks (blocksAfter h t) (s.min.getD 0) (s.max.getD 0) := by
    unfold blocksAfter
    have htake : (List.finRange (n - 1)).take (t + 1) =
        (List.finRange (n - 1)).take t ++ [⟨t, ht⟩] := by
      rw [List.take_add_one]
      have hlen : (List.finRange (n - 1)).length = n - 1 := List.length_finRange
      have hmem : t < (List.finRange (n - 1)).length := by omega
      rw [List.getElem?_eq_getElem hmem]
      have hget : (List.finRange (n - 1))[t] = (⟨t, ht⟩ : Fin (n - 1)) := by
        rw [List.getElem_finRange]
        ext
        simp
      rw [hget]
      simp
    rw [htake, List.foldl_append]
    simp
  exact hstep

/-- Merging two blocks shortens the block list by one. -/
private theorem length_mergeBlocks_aux {n : ℕ} (bs : List (Finset (Fin n))) (a b : ℕ)
    (hb : b < bs.length) : (mergeBlocks bs a b).length = bs.length - 1 := by
  unfold mergeBlocks
  rw [List.length_eraseIdx, List.length_set]
  simp [hb]

/-- After `t` mergers, `n - t` blocks remain. -/
private theorem length_blocksAfter_aux {n : ℕ} (h : RankedHistory n) (t : ℕ)
    (ht : t ≤ n - 1) : (blocksAfter h t).length = n - t := by
  induction t with
  | zero =>
    rw [blocksAfter_zero_aux, List.length_map, List.length_finRange, Nat.sub_zero]
  | succ t ih =>
    have ht' : t ≤ n - 1 := by omega
    have hlt : t < n - 1 := by omega
    rw [blocksAfter_step_aux h t hlt]
    have hcard : ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).card = 2 :=
      mapPair_card_aux (h ⟨t, hlt⟩)
    have hb : ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).max.getD 0 <
        (blocksAfter h t).length := by
      rw [ih ht']
      have hmem := pairMax_getD_mem_aux _ hcard
      have hlt' := mapPair_mem_lt_aux (h ⟨t, hlt⟩) _ hmem
      simpa using hlt'
    rw [length_mergeBlocks_aux _ _ _ hb, ih ht']
    omega

/-- The merger positions are valid distinct indices into the block list. -/
private theorem merge_idx {n : ℕ} (h : RankedHistory n) {t : ℕ} (hlt : t < n - 1) :
    ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).min.getD 0 < (blocksAfter h t).length ∧
    ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).max.getD 0 < (blocksAfter h t).length ∧
    ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).min.getD 0 ≠
      ((h ⟨t, hlt⟩).1.map Fin.valEmbedding).max.getD 0 := by
  have hcard := mapPair_card_aux (h ⟨t, hlt⟩)
  rw [length_blocksAfter_aux h t hlt.le]
  refine ⟨?_, ?_, ne_of_lt (pairMin_lt_pairMax_aux _ hcard)⟩
  · simpa using mapPair_mem_lt_aux (h ⟨t, hlt⟩) _ (pairMin_getD_mem_aux _ hcard)
  · simpa using mapPair_mem_lt_aux (h ⟨t, hlt⟩) _ (pairMax_getD_mem_aux _ hcard)

/-- The ancestral partition at step `t` is the block list viewed as a set. -/
private theorem partitionsOf_getD_aux {n : ℕ} (h : RankedHistory n) {t : ℕ}
    (ht : t < n) : (partitionsOf h).getD t ∅ = (blocksAfter h t).toFinset := by
  simp [partitionsOf, blocksOf, ht]

/-- Every block persists into a block of the next partition: it is either unchanged
or one side of the merged pair. -/
private theorem coarse_step {n : ℕ} (h : RankedHistory n) {t : ℕ} (ht : t + 1 < n)
    (B : Finset (Fin n)) (hB : B ∈ blocksAfter h t) :
    ∃ B' ∈ blocksAfter h (t + 1), B ⊆ B' := by
  obtain ⟨X, -, Y, -, -, heq⟩ := partitionsOf_getD_succ h ht
  rw [partitionsOf_getD_aux h (by omega : t < n), partitionsOf_getD_aux h ht] at heq
  have hBt : B ∈ (blocksAfter h t).toFinset := List.mem_toFinset.mpr hB
  by_cases hBX : B = X
  · refine ⟨X ∪ Y, List.mem_toFinset.mp ?_,
      by rw [hBX]; exact Finset.subset_union_left⟩
    rw [heq]
    exact Finset.mem_insert_self _ _
  by_cases hBY : B = Y
  · refine ⟨X ∪ Y, List.mem_toFinset.mp ?_,
      by rw [hBY]; exact Finset.subset_union_right⟩
    rw [heq]
    exact Finset.mem_insert_self _ _
  · refine ⟨B, List.mem_toFinset.mp ?_, Finset.Subset.rfl⟩
    rw [heq]
    exact Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hBY, Finset.mem_erase.mpr ⟨hBX, hBt⟩⟩)

/-- Every block persists into a block of every later partition. -/
private theorem coarse_iter {n : ℕ} (h : RankedHistory n) {q Q : ℕ} (hle : q ≤ Q)
    (hlt : Q < n) (B : Finset (Fin n)) (hB : B ∈ blocksAfter h q) :
    ∃ B' ∈ blocksAfter h Q, B ⊆ B' := by
  have key : ∀ d t, t + d ≤ Q →
      ∀ B ∈ blocksAfter h t, ∃ B' ∈ blocksAfter h (t + d), B ⊆ B' := by
    intro d
    induction d with
    | zero => intro t _ B hB; exact ⟨B, by simpa using hB, Finset.Subset.rfl⟩
    | succ d ih =>
      intro t hle B hB
      obtain ⟨B', hB', hBB'⟩ := ih t (by omega) B hB
      obtain ⟨B'', hB'', hB'B''⟩ := coarse_step h (by omega : t + d + 1 < n) B' hB'
      refine ⟨B'', by simpa [show t + (d + 1) = t + d + 1 by omega] using hB'',
        hBB'.trans hB'B''⟩
  have hQ : q + (Q - q) = Q := by omega
  have hmem := key (Q - q) q (by omega) B hB
  rw [hQ] at hmem
  exact hmem

/-- If every block after `Q` mergers lies in some population, so does every block
after `q ≤ Q` mergers: earlier blocks are contained in later ones. -/
private theorem fits_mono {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {q Q : ℕ} (hle : q ≤ Q) (hlt : Q < n) (hf : fits P G Q) : fits P G q := by
  have hf' : ∀ B ∈ blocksAfter G Q, (P.any fun z => decide (B ⊆ z)) = true :=
    List.all_eq_true.mp hf
  change (blocksAfter G q).all (fun B => P.any fun z => decide (B ⊆ z)) = true
  rw [List.all_eq_true]
  intro B hB
  obtain ⟨B', hB', hBB'⟩ := coarse_iter G hle hlt B hB
  rw [List.any_eq_true]
  obtain ⟨z, hzP, hz⟩ := List.any_eq_true.mp (hf' B' hB')
  simp only [decide_eq_true_eq] at hz ⊢
  exact ⟨z, hzP, hBB'.trans hz⟩

/-- One merger step with explicit positions into the block list. -/
private theorem step_eq {n : ℕ} (G : RankedHistory n) {t : ℕ} (hlt : t < n - 1) :
    ∃ a b : ℕ, a < (blocksAfter G t).length ∧ b < (blocksAfter G t).length ∧
      a ≠ b ∧ blocksAfter G (t + 1) = mergeBlocks (blocksAfter G t) a b := by
  obtain ⟨ha, hb, hab⟩ := merge_idx G hlt
  exact ⟨_, _, ha, hb, hab, blocksAfter_step_aux G t hlt⟩

/-- Counting a predicate through removal of one entry. -/
private theorem countP_eraseIdx_aux {α : Type*} (p : α → Bool) (l : List α) (b : ℕ)
    (hb : b < l.length) :
    (l.eraseIdx b).countP p + (if p l[b] then 1 else 0) = l.countP p := by
  induction l generalizing b with
  | nil => simp at hb
  | cons a l ih =>
    cases b with
    | zero =>
      change l.countP p + (if p a then 1 else 0) = (a :: l).countP p
      rw [List.countP_cons]
    | succ b =>
      have hb' : b < l.length := by simpa using hb
      have hi := ih b hb'
      change (a :: l.eraseIdx b).countP p + (if p l[b] then 1 else 0) =
        (a :: l).countP p
      rw [List.countP_cons, List.countP_cons]
      omega

/-- Counting blocks contained in `z` through a merger of two positions. -/
private theorem countP_mergeBlocks {n : ℕ} (bs : List (Finset (Fin n))) (a b : ℕ)
    (ha : a < bs.length) (hb : b < bs.length) (hab : a ≠ b) (z : Finset (Fin n)) :
    (mergeBlocks bs a b).countP (fun B => decide (B ⊆ z)) +
        (if decide (bs[a] ⊆ z) then 1 else 0) +
        (if decide (bs[b] ⊆ z) then 1 else 0) =
      bs.countP (fun B => decide (B ⊆ z)) +
        (if decide (bs[a] ∪ bs[b] ⊆ z) then 1 else 0) := by
  have hU : bs.getD a ∅ ∪ bs.getD b ∅ = bs[a] ∪ bs[b] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, Option.getD_some]
  unfold mergeBlocks
  rw [hU]
  have hset := List.countP_set (p := fun B => decide (B ⊆ z))
    (a := bs[a] ∪ bs[b]) ha
  have hlen : b < (bs.set a (bs[a] ∪ bs[b])).length := by
    rwa [List.length_set]
  have herase := countP_eraseIdx_aux (fun B => decide (B ⊆ z)) _ b hlen
  have hget : (bs.set a (bs[a] ∪ bs[b]))[b] = bs[b] :=
    List.getElem_set_ne hab hlen
  rw [hget] at herase
  have hX : (if decide (bs[a] ⊆ z) then 1 else 0) ≤
      bs.countP (fun B => decide (B ⊆ z)) := by
    by_cases h : decide (bs[a] ⊆ z) = true
    · have e : (if decide (bs[a] ⊆ z) then 1 else 0) = 1 := by simp [h]
      rw [e]
      exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem ha, h⟩
    · have e : (if decide (bs[a] ⊆ z) then 1 else 0) = 0 := by simp [h]
      rw [e]
      exact Nat.zero_le _
  omega

/-- The merged block appears in the merged block list. -/
private theorem union_mem_step {n : ℕ} (bs : List (Finset (Fin n))) (a b : ℕ)
    (ha : a < bs.length) (hb : b < bs.length) (hab : a ≠ b) :
    bs[a] ∪ bs[b] ∈ mergeBlocks bs a b := by
  have hU : bs.getD a ∅ ∪ bs.getD b ∅ = bs[a] ∪ bs[b] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, Option.getD_some]
  unfold mergeBlocks
  rw [hU, List.mem_eraseIdx_iff_getElem]
  refine ⟨a, by rwa [List.length_set], hab, List.getElem_set_self ?_⟩
  rwa [List.length_set]

/-- Pascal's rule for choosing two. -/
private theorem pascal_two (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  have h := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at h
  have e1 : Nat.succ m = m + 1 := rfl
  have e2 : Nat.succ 1 = 2 := rfl
  rw [e1, e2] at h
  omega

/-- Choosing two strictly grows from `K - 1` to `K` for `K ≥ 2`. -/
private theorem choose_two_lt_succ {K : ℕ} (hK : 2 ≤ K) :
    (K - 1).choose 2 < K.choose 2 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel, pascal_two]
  have hK' : 1 ≤ K' := by omega
  omega

/-- One feasible merger strictly lowers the total rate. -/
private theorem rate_step {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {t : ℕ} (hlt : t + 1 < n) (hf : fits P G (t + 1)) :
    totalRate P G (t + 1) < totalRate P G t := by
  have hlt' : t < n - 1 := by omega
  obtain ⟨a, b, ha, hb, hab, hstep⟩ := step_eq G hlt'
  have hUmem : (blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ∈
      blocksAfter G (t + 1) := by
    rw [hstep]
    exact union_mem_step _ _ _ ha hb hab
  have hf' : ∀ B ∈ blocksAfter G (t + 1),
      (P.any fun z => decide (B ⊆ z)) = true :=
    List.all_eq_true.mp hf
  obtain ⟨z₀, hz₀P, hz₀dec⟩ := List.any_eq_true.mp (hf' _ hUmem)
  simp only [decide_eq_true_eq] at hz₀dec
  have hocc : ∀ z : Finset (Fin n),
      occupancy G (t + 1) z +
        (if decide ((blocksAfter G t)[a] ⊆ z) then 1 else 0) +
        (if decide ((blocksAfter G t)[b] ⊆ z) then 1 else 0) =
        occupancy G t z +
          (if decide ((blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ⊆ z)
            then 1 else 0) := by
    intro z
    have hcount := countP_mergeBlocks (blocksAfter G t) a b ha hb hab z
    simp only [occupancy, ← List.countP_eq_length_filter, hstep]
    exact hcount
  have hle : ∀ z ∈ P, (occupancy G (t + 1) z).choose 2 ≤
      (occupancy G t z).choose 2 := by
    intro z _
    apply Nat.choose_le_choose 2
    have hcount := hocc z
    by_cases hU : (blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ⊆ z
    · have hX : (blocksAfter G t)[a] ⊆ z := Finset.subset_union_left.trans hU
      have hY : (blocksAfter G t)[b] ⊆ z := Finset.subset_union_right.trans hU
      have eX : (if decide ((blocksAfter G t)[a] ⊆ z) then 1 else 0) = 1 := by
        simp [hX]
      have eY : (if decide ((blocksAfter G t)[b] ⊆ z) then 1 else 0) = 1 := by
        simp [hY]
      have eU : (if decide ((blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ⊆ z)
          then 1 else 0) = 1 := by
        simp [hU]
      omega
    · have eU : (if decide ((blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ⊆ z)
          then 1 else 0) = 0 := by
        simp [hU]
      omega
  have hX₀ : (blocksAfter G t)[a] ⊆ z₀ := Finset.subset_union_left.trans hz₀dec
  have hY₀ : (blocksAfter G t)[b] ⊆ z₀ := Finset.subset_union_right.trans hz₀dec
  have hKeq : occupancy G (t + 1) z₀ = occupancy G t z₀ - 1 := by
    have hcount := hocc z₀
    have eX : (if decide ((blocksAfter G t)[a] ⊆ z₀) then 1 else 0) = 1 := by
      simp [hX₀]
    have eY : (if decide ((blocksAfter G t)[b] ⊆ z₀) then 1 else 0) = 1 := by
      simp [hY₀]
    have eU : (if decide ((blocksAfter G t)[a] ∪ (blocksAfter G t)[b] ⊆ z₀)
        then 1 else 0) = 1 := by
      simp [hz₀dec]
    omega
  have hK2 : 2 ≤ occupancy G t z₀ := by
    have herase := countP_eraseIdx_aux (fun B => decide (B ⊆ z₀))
      (blocksAfter G t) b hb
    simp only [occupancy, ← List.countP_eq_length_filter] at herase ⊢
    have hXmem : (blocksAfter G t)[a] ∈ (blocksAfter G t).eraseIdx b :=
      List.mem_eraseIdx_iff_getElem.mpr ⟨a, ha, hab, rfl⟩
    have h1 : 1 ≤ ((blocksAfter G t).eraseIdx b).countP
        (fun B => decide (B ⊆ z₀)) :=
      List.countP_pos_iff.mpr ⟨_, hXmem, by simp [hX₀]⟩
    have eY : (if decide ((blocksAfter G t)[b] ⊆ z₀) then 1 else 0) = 1 := by
      simp [hY₀]
    omega
  have hltchoose : (occupancy G (t + 1) z₀).choose 2 <
      (occupancy G t z₀).choose 2 := by
    rw [hKeq]
    exact choose_two_lt_succ hK2
  simp only [totalRate]
  exact List.sum_lt_sum _ _ hle ⟨z₀, hz₀P, hltchoose⟩

/-- Feasible rates strictly decrease along the prescribed mergers. -/
private theorem rate_lt {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    {q m : ℕ} (h : q + m < n) (hf : fits P G (q + m)) {j k : ℕ}
    (_hj : j ≤ m) (hk : k ≤ m) (hlt : j < k) :
    totalRate P G (q + k) < totalRate P G (q + j) := by
  have step : ∀ j, j + 1 ≤ m → totalRate P G (q + (j + 1)) < totalRate P G (q + j) := by
    intro j hj
    have hf1 : fits P G (q + j + 1) :=
      fits_mono P G (by omega : q + j + 1 ≤ q + m) (by omega) hf
    have hstep := rate_step P G (t := q + j) (show q + j + 1 < n by omega) hf1
    have e : q + (j + 1) = q + j + 1 := by omega
    rwa [e]
  have key : ∀ d j, j + d ≤ m → j < j + d →
      totalRate P G (q + (j + d)) < totalRate P G (q + j) := by
    intro d
    induction d with
    | zero => intro j _ hlt; omega
    | succ d ih =>
      intro j hle hlt
      by_cases hd : d = 0
      · subst hd
        change totalRate P G (q + (j + 1)) < totalRate P G (q + j)
        exact step j (by omega)
      · have h1 := ih (j + 1) (by omega) (by omega)
        have h2 := step j (by omega)
        change totalRate P G (q + (j + (d + 1))) < totalRate P G (q + j)
        have e : q + (j + (d + 1)) = q + ((j + 1) + d) := by omega
        rw [e]
        exact lt_trans h1 h2
  have hkey := key (k - j) j (by omega) (by omega)
  rwa [show q + (j + (k - j)) = q + k by omega] at hkey

/-- The ordered-pair exponential integral: for `a ≠ b`,
`∫₀ᵗ e^{au} e^{b(t-u)} du = (e^{bt} - e^{at})/(b - a)`. -/
private theorem integral_exp_mul_exp {a b t : ℝ} (hne : a ≠ b) :
    ∫ u in (0 : ℝ)..t, Real.exp (a * u) * Real.exp (b * (t - u)) =
      (Real.exp (b * t) - Real.exp (a * t)) / (b - a) := by
  have hexp : ∀ u : ℝ, Real.exp (a * u) * Real.exp (b * (t - u))
      = Real.exp (b * t) * Real.exp ((a - b) * u) := by
    intro u
    simp only [← Real.exp_add]
    congr 1
    ring
  simp only [hexp]
  rw [intervalIntegral.integral_const_mul]
  have hFTC : ∫ u in (0 : ℝ)..t, Real.exp ((a - b) * u)
      = (Real.exp ((a - b) * t) - 1) / (a - b) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u => Real.exp ((a - b) * u) / (a - b))
          (Real.exp ((a - b) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun u => (a - b) * u) (a - b) x := by
        simpa using (hasDerivAt_id x).const_mul (a - b)
      have h2 := h1.exp
      have h3 : HasDerivAt (fun u => Real.exp ((a - b) * u) / (a - b))
          (Real.exp ((a - b) * x) * (a - b) / (a - b)) x :=
        h2.div_const (a - b)
      have hne' : (a - b) ≠ 0 := sub_ne_zero.mpr hne
      have hcancel : Real.exp ((a - b) * x) * (a - b) / (a - b)
          = Real.exp ((a - b) * x) := by
        field_simp
      rwa [hcancel] at h3
    have hcont : Continuous (fun u => Real.exp ((a - b) * u)) := by fun_prop
    have hint : IntervalIntegrable (fun u => Real.exp ((a - b) * u))
        MeasureTheory.volume 0 t :=
      hcont.intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [mul_zero, Real.exp_zero, sub_div] using hftc
  rw [hFTC]
  have h1 : Real.exp (b * t) * Real.exp ((a - b) * t) = Real.exp (a * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : Real.exp (b * t) * (Real.exp ((a - b) * t) - 1)
      = -(Real.exp (b * t) - Real.exp (a * t)) := by
    rw [mul_sub, mul_one, h1]
    ring
  have hden : (a - b) = -(b - a) := by ring
  rw [← mul_div_assoc, hnum, hden, neg_div_neg_eq]

/-- Lagrange interpolation of the constant function `1`: for distinct nodes
`x 0, …, x m` and any point `a`,
`∑ j, ∏ k ≠ j, (x k - a)/(x k - x j) = 1`. -/
private theorem lagrange_sum {m : ℕ} (x : ℕ → ℝ) (a : ℝ)
    (hdist : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → x j ≠ x k) :
    ∑ j ∈ Finset.range (m + 1), ∏ k ∈ (Finset.range (m + 1)).erase j,
      (x k - a) / (x k - x j) = 1 := by
  have hvs : Set.InjOn x ↑(Finset.range (m + 1)) := by
    intro j hj k hk hjk
    simp only [Finset.mem_coe, Finset.mem_range] at hj hk
    by_contra hne
    exact hdist j k hj hk hne hjk
  have hne : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hsum := Lagrange.sum_basis (s := Finset.range (m + 1)) (v := x) hvs hne
  have heval := congrArg (Polynomial.eval a) hsum
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  rw [← heval]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < m + 1 := Finset.mem_range.mp hj
  simp only [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hk' : k < m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  have hne1 : x k - x j ≠ 0 := sub_ne_zero.mpr (hdist k j hk' hj' hkj)
  have hne2 : x j - x k ≠ 0 := sub_ne_zero.mpr (hdist j k hj' hk' (Ne.symm hkj))
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  field_simp
  ring

/-- The partial-fraction form: with `D j = ∏ k ≠ j, (x k - x j)` and
`E = ∏ k, (x k - a)`, one has `∑ j, 1/((x j - a) * D j) = 1/E`. -/
private theorem lagrange_inv {m : ℕ} (x : ℕ → ℝ) (a : ℝ)
    (hdist : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → x j ≠ x k)
    (ha : ∀ j, j < m + 1 → x j ≠ a) :
    ∑ j ∈ Finset.range (m + 1),
        1 / ((x j - a) * ∏ k ∈ (Finset.range (m + 1)).erase j, (x k - x j))
      = 1 / ∏ k ∈ Finset.range (m + 1), (x k - a) := by
  have hE : ∏ k ∈ Finset.range (m + 1), (x k - a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (ha k (Finset.mem_range.mp hk))
  have hlag := lagrange_sum x a hdist
  have hterm : ∀ j ∈ Finset.range (m + 1),
      ∏ k ∈ (Finset.range (m + 1)).erase j, (x k - a) / (x k - x j) =
        (∏ k ∈ Finset.range (m + 1), (x k - a)) *
          (1 / ((x j - a) * ∏ k ∈ (Finset.range (m + 1)).erase j, (x k - x j))) := by
    intro j hj
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hja : x j - a ≠ 0 := sub_ne_zero.mpr (ha j hj')
    have herase := Finset.mul_prod_erase (Finset.range (m + 1)) (fun k => x k - a) hj
    have hA : ∏ k ∈ (Finset.range (m + 1)).erase j, (x k - a)
        = (∏ k ∈ Finset.range (m + 1), (x k - a)) / (x j - a) := by
      rw [eq_div_iff hja, mul_comm]
      exact herase
    simp only [Finset.prod_div_distrib, hA, div_div, mul_one_div]
  rw [Finset.sum_congr rfl hterm] at hlag
  rw [← Finset.mul_sum] at hlag
  rw [eq_div_iff hE]
  exact (mul_comm _ _).trans hlag

/-- Erasing `j + 1` then `0` from `range (m+1+1)` leaves the successors of
`range (m+1)` with `j` erased. -/
private theorem erase_succ_image {m : ℕ} (j : ℕ) :
    ((Finset.range (m + 1 + 1)).erase (j + 1)).erase 0
      = Finset.image Nat.succ ((Finset.range (m + 1)).erase j) := by
  ext k
  constructor
  · intro h
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at h
    obtain ⟨hk3, hk2, hk1⟩ := h
    rw [Finset.mem_image]
    exact ⟨k - 1, by rw [Finset.mem_erase, Finset.mem_range]; omega, by omega⟩
  · intro h
    rw [Finset.mem_image] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    rw [Finset.mem_erase, Finset.mem_range] at hi
    obtain ⟨hi2, hi1⟩ := hi
    exact ⟨by omega, by omega, by omega⟩

/-- Products over successors reindex through erasure. -/
private theorem prod_erase_succ {m : ℕ} (g : ℕ → ℝ) (j : ℕ) :
    ∏ k ∈ ((Finset.range (m + 1 + 1)).erase (j + 1)).erase 0, g k
      = ∏ k ∈ (Finset.range (m + 1)).erase j, g (k + 1) := by
  have hinj : ∀ x ∈ (Finset.range (m + 1)).erase j,
      ∀ y ∈ (Finset.range (m + 1)).erase j, Nat.succ x = Nat.succ y → x = y := by
    intro x _ y _ h
    exact Nat.succ_inj.mp h
  rw [erase_succ_image, Finset.prod_image hinj]

/-- Erasing `0` from `range (m+1+1)` leaves the successors of `range (m+1)`. -/
private theorem erase_zero_image {m : ℕ} :
    (Finset.range (m + 1 + 1)).erase 0
      = Finset.image Nat.succ (Finset.range (m + 1)) := by
  ext k
  constructor
  · intro h
    rw [Finset.mem_erase, Finset.mem_range] at h
    obtain ⟨hk1, hk2⟩ := h
    rw [Finset.mem_image]
    exact ⟨k - 1, by rw [Finset.mem_range]; omega, by omega⟩
  · intro h
    rw [Finset.mem_image] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.mem_erase, Finset.mem_range]
    rw [Finset.mem_range] at hi
    exact ⟨by omega, by omega⟩

/-- Products over nonzero indices reindex through successors. -/
private theorem prod_erase_zero {m : ℕ} (g : ℕ → ℝ) :
    ∏ k ∈ (Finset.range (m + 1 + 1)).erase 0, g k
      = ∏ k ∈ Finset.range (m + 1), g (k + 1) := by
  have hinj : ∀ x ∈ Finset.range (m + 1), ∀ y ∈ Finset.range (m + 1),
      Nat.succ x = Nat.succ y → x = y := by
    intro x _ y _ h
    exact Nat.succ_inj.mp h
  rw [erase_zero_image, Finset.prod_image hinj]

/-- Unfolded form of the spectral sum. -/
private theorem spectral_eq {n : ℕ} (P : List (Finset (Fin n))) (G : RankedHistory n)
    (q m : ℕ) (t : ℝ) : spectral P G q m t
    = ∑ j ∈ Finset.range (m + 1),
      Real.exp (-(totalRate P G (q + j) : ℝ) * t) /
        ∏ k ∈ (Finset.range (m + 1)).erase j,
          ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + j) : ℝ)) := by
  rfl

/-- One integration step: the ordered integral over `m + 1` mergers equals the
spectral sum, given the equality for `m` mergers at the next prefix. -/
private theorem step_eq_spectral {n : ℕ} (P : List (Finset (Fin n)))
    (G : RankedHistory n) (q m : ℕ) (t : ℝ) (h : q + (m + 1) < n)
    (hf : fits P G (q + (m + 1)))
    (ih : ∀ s : ℝ, intervalMass P G (q + 1) m s = spectral P G (q + 1) m s) :
    intervalMass P G q (m + 1) t = spectral P G q (m + 1) t := by
  have hRne : ∀ j k, j ≤ m + 1 → k ≤ m + 1 → j ≠ k →
      (totalRate P G (q + j) : ℝ) ≠ (totalRate P G (q + k) : ℝ) := by
    intro j k hj hk hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' := rate_lt P G h hf hj hk hlt
      have hcast : (totalRate P G (q + k) : ℝ) < (totalRate P G (q + j) : ℝ) := by
        exact_mod_cast hlt'
      exact ne_of_gt hcast
    · have hlt' := rate_lt P G h hf hk hj hlt
      have hcast : (totalRate P G (q + j) : ℝ) < (totalRate P G (q + k) : ℝ) := by
        exact_mod_cast hlt'
      exact ne_of_lt hcast
  have hcond : q < n - 1 ∧ fits P G (q + 1) := by
    refine ⟨by omega, ?_⟩
    exact fits_mono P G (by omega : q + 1 ≤ q + (m + 1)) (by omega) hf
  have hq0 : totalRate P G q = totalRate P G (q + 0) := by rw [Nat.add_zero]
  simp only [intervalMass]
  rw [ite_eq_left hcond, hq0]
  simp only [ih, spectral_eq P G (q + 1) m]
  simp only [show ∀ j : ℕ, q + 1 + j = q + (j + 1) from fun j => by omega]
  simp only [Finset.mul_sum]
  have hint : ∀ j ∈ Finset.range (m + 1), IntervalIntegrable
      (fun u => Real.exp (-(totalRate P G (q + 0) : ℝ) * u) *
        (Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * (t - u)) /
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ))))
      MeasureTheory.volume 0 t := by
    intro j hj
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [intervalIntegral.integral_finsetSum hint]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (∫ u in (0 : ℝ)..t, Real.exp (-(totalRate P G (q + 0) : ℝ) * u) *
        (Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * (t - u)) /
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ))))
      = (Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) -
          Real.exp (-(totalRate P G (q + 0) : ℝ) * t)) /
        (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ))) := by
    intro j hj
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hRj : (totalRate P G (q + 0) : ℝ) ≠ (totalRate P G (q + (j + 1)) : ℝ) :=
      hRne 0 (j + 1) (by omega) (by omega) (by omega)
    have hne : (-(totalRate P G (q + 0) : ℝ)) ≠ (-(totalRate P G (q + (j + 1)) : ℝ)) :=
      fun h => hRj (by simpa using congrArg Neg.neg h)
    have hinter := integral_exp_mul_exp (a := (-(totalRate P G (q + 0) : ℝ)))
      (b := (-(totalRate P G (q + (j + 1)) : ℝ))) (t := t) hne
    have hD' : (-(totalRate P G (q + (j + 1)) : ℝ)) - (-(totalRate P G (q + 0) : ℝ))
        = (totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ) := by ring
    rw [hD'] at hinter
    simp only [← mul_div_assoc, intervalIntegral.integral_div, hinter, div_div]
  rw [Finset.sum_congr rfl hterm]
  rw [spectral_eq P G q (m + 1) t]
  have hsplit : (∑ j ∈ Finset.range (m + 1 + 1),
        Real.exp (-(totalRate P G (q + j) : ℝ) * t) /
          ∏ k ∈ (Finset.range (m + 1 + 1)).erase j,
            ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + j) : ℝ)))
      = (∑ j ∈ Finset.range (m + 1),
          Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) /
            ∏ k ∈ (Finset.range (m + 1 + 1)).erase (j + 1),
              ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))) +
        Real.exp (-(totalRate P G (q + 0) : ℝ) * t) /
          ∏ k ∈ (Finset.range (m + 1 + 1)).erase 0,
            ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + 0) : ℝ)) :=
    Finset.sum_range_succ' _ _
  rw [hsplit]
  have hE : ∀ j ∈ Finset.range (m + 1),
      ∏ k ∈ (Finset.range (m + 1 + 1)).erase (j + 1),
          ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))
        = ((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ)) := by
    intro j hj
    have h0mem : 0 ∈ (Finset.range (m + 1 + 1)).erase (j + 1) := by
      rw [Finset.mem_erase]
      exact ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hsplit0 : ((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
          ∏ k ∈ ((Finset.range (m + 1 + 1)).erase (j + 1)).erase 0,
            ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))
        = ∏ k ∈ (Finset.range (m + 1 + 1)).erase (j + 1),
            ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) :=
      Finset.mul_prod_erase _
        (fun k => (totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))
        h0mem
    have hre : ∏ k ∈ ((Finset.range (m + 1 + 1)).erase (j + 1)).erase 0,
          ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))
        = ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ)) :=
      prod_erase_succ
        (fun k => (totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) j
    rw [← hsplit0, hre]
  have hE0 : ∏ k ∈ (Finset.range (m + 1 + 1)).erase 0,
        ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + 0) : ℝ))
      = ∏ k ∈ Finset.range (m + 1),
          ((totalRate P G (q + (k + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ)) :=
    prod_erase_zero
      (fun k => (totalRate P G (q + k) : ℝ) - (totalRate P G (q + 0) : ℝ))
  have hEterm : ∀ j ∈ Finset.range (m + 1),
      Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) /
          ∏ k ∈ (Finset.range (m + 1 + 1)).erase (j + 1),
            ((totalRate P G (q + k) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ))
        = Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) /
          (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
            ∏ k ∈ (Finset.range (m + 1)).erase j,
              ((totalRate P G (q + (k + 1)) : ℝ) -
                (totalRate P G (q + (j + 1)) : ℝ))) := by
    intro j hj
    rw [hE j hj]
  rw [Finset.sum_congr rfl hEterm, hE0]
  have hsub : ∀ j ∈ Finset.range (m + 1),
      (Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) -
          Real.exp (-(totalRate P G (q + 0) : ℝ) * t)) /
          (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
            ∏ k ∈ (Finset.range (m + 1)).erase j,
              ((totalRate P G (q + (k + 1)) : ℝ) -
                (totalRate P G (q + (j + 1)) : ℝ)))
        = Real.exp (-(totalRate P G (q + (j + 1)) : ℝ) * t) /
            (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
              ∏ k ∈ (Finset.range (m + 1)).erase j,
                ((totalRate P G (q + (k + 1)) : ℝ) -
                  (totalRate P G (q + (j + 1)) : ℝ))) -
          Real.exp (-(totalRate P G (q + 0) : ℝ) * t) /
            (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
              ∏ k ∈ (Finset.range (m + 1)).erase j,
                ((totalRate P G (q + (k + 1)) : ℝ) -
                  (totalRate P G (q + (j + 1)) : ℝ))) := by
    intro j hj
    rw [sub_div]
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib]
  have hmul : ∀ j ∈ Finset.range (m + 1),
      Real.exp (-(totalRate P G (q + 0) : ℝ) * t) /
          (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
            ∏ k ∈ (Finset.range (m + 1)).erase j,
              ((totalRate P G (q + (k + 1)) : ℝ) -
                (totalRate P G (q + (j + 1)) : ℝ)))
        = Real.exp (-(totalRate P G (q + 0) : ℝ) * t) *
          (1 / (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
            ∏ k ∈ (Finset.range (m + 1)).erase j,
              ((totalRate P G (q + (k + 1)) : ℝ) -
                (totalRate P G (q + (j + 1)) : ℝ)))) := by
    intro j hj
    rw [mul_one_div]
  rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
  have hdist' : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k →
      (totalRate P G (q + (j + 1)) : ℝ) ≠ (totalRate P G (q + (k + 1)) : ℝ) := by
    intro j k hj hk hne
    exact hRne (j + 1) (k + 1) (by omega) (by omega) (by omega)
  have ha' : ∀ j, j < m + 1 →
      (totalRate P G (q + (j + 1)) : ℝ) ≠ (totalRate P G (q + 0) : ℝ) := by
    intro j hj
    exact hRne (j + 1) 0 (by omega) (by omega) (by omega)
  have hlag : (∑ j ∈ Finset.range (m + 1),
        1 / (((totalRate P G (q + (j + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ))))
      = 1 / ∏ k ∈ Finset.range (m + 1),
        ((totalRate P G (q + (k + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ)) :=
    lagrange_inv (fun j => (totalRate P G (q + (j + 1)) : ℝ))
      (totalRate P G (q + 0) : ℝ) hdist' ha'
  have hneg : ∀ j ∈ Finset.range (m + 1),
      1 / (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ)))
        = -(1 / (((totalRate P G (q + (j + 1)) : ℝ) -
            (totalRate P G (q + 0) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ)))) := by
    intro j hj
    have hj' : j < m + 1 := Finset.mem_range.mp hj
    have hDj : ∏ k ∈ (Finset.range (m + 1)).erase j,
          ((totalRate P G (q + (k + 1)) : ℝ) -
            (totalRate P G (q + (j + 1)) : ℝ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have hkk : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk' : k < m + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      exact sub_ne_zero.mpr (hRne (k + 1) (j + 1) (by omega) (by omega) (by omega))
    have hD1 : (totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (hRne 0 (j + 1) (by omega) (by omega) (by omega))
    have hD2 : (totalRate P G (q + (j + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (hRne (j + 1) 0 (by omega) (by omega) (by omega))
    have hP1 : (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
        ∏ k ∈ (Finset.range (m + 1)).erase j,
          ((totalRate P G (q + (k + 1)) : ℝ) -
            (totalRate P G (q + (j + 1)) : ℝ))) ≠ 0 :=
      mul_ne_zero hD1 hDj
    have hP2 : (((totalRate P G (q + (j + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ)) *
        ∏ k ∈ (Finset.range (m + 1)).erase j,
          ((totalRate P G (q + (k + 1)) : ℝ) -
            (totalRate P G (q + (j + 1)) : ℝ))) ≠ 0 :=
      mul_ne_zero hD2 hDj
    field_simp
    ring
  have hB' : (∑ j ∈ Finset.range (m + 1),
        1 / (((totalRate P G (q + 0) : ℝ) - (totalRate P G (q + (j + 1)) : ℝ)) *
          ∏ k ∈ (Finset.range (m + 1)).erase j,
            ((totalRate P G (q + (k + 1)) : ℝ) -
              (totalRate P G (q + (j + 1)) : ℝ))))
      = -(1 / ∏ k ∈ Finset.range (m + 1),
        ((totalRate P G (q + (k + 1)) : ℝ) - (totalRate P G (q + 0) : ℝ))) := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, hlag]
  rw [hB']
  ring

/-- The ordered waiting-time weight over any feasible prefix equals its spectral sum. -/
private theorem intervalMass_eq_spectral_aux {n : ℕ} (P : List (Finset (Fin n)))
    (G : RankedHistory n) (q m : ℕ) (t : ℝ) (h : q + m < n)
    (hf : fits P G (q + m)) :
    intervalMass P G q m t = spectral P G q m t := by
  induction m generalizing q t with
  | zero => exact (spectral_noJump P G q t).symm
  | succ m ih =>
    refine step_eq_spectral P G q m t h hf (fun s => ih (q + 1) s (by omega) ?_)
    rwa [show q + 1 + m = q + (m + 1) by omega]

/-- Let $e<n-2$ be a finite epoch with populations $P$ and
duration $t=a_{e+1}-a_e$. Assume $q+m<n$ and every lineage block after $q+m$ prescribed
mergers lies in some member of $P$. With $r_j=\operatorname{totalRate}(P,G,q+j)$, Theorem 3
identifies the ordered waiting-time integral, including final survival, with the spectral sum:

$$I_P(q,m,t)=\sum_{j=0}^m \frac{\exp(-r_jt)}{\prod_{0\le k\le m,\ k\ne j}(r_k-r_j)}.$$

The feasible rates are distinct; $m=0$ gives ordinary survival, with denominator one. -/
public theorem intervalMass_eq_spectral {n : ℕ} (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) (q m : ℕ) (h : q + m < n) (hf : fits (epoch S e).1 G (q + m)) :
    intervalMass (epoch S e).1 G q m (epoch S e).2
      = spectral (epoch S e).1 G q m (epoch S e).2 := by
  exact intervalMass_eq_spectral_aux _ _ _ _ _ h hf

end Domains.Biology.PopulationGenetics.RankedGeneTree
