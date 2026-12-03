/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.AffineAlignment
public import CSLibExt.Algorithms.Lean.DynamicProgramming.AlignmentBridges
public import CSLibExt.Algorithms.Lean.DynamicProgramming.BandLemma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The block-chain lemma for edit-distance neighbours

Draft.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Filtering.BlockChain

open Cslib.Algorithms.Lean

variable {α : Type*}

/-! ### Blocks -/

-- The start `w 0 + ⋯ + w (k - 1)` of block `k`, positions numbered from `0`.
def blockStart {b : ℕ} (w : Fin b → ℕ) (k : Fin b) : ℕ := ((List.ofFn w).take k).sum

-- Block `k` of a string: its `w k` letters from position `blockStart w k`.
def blockOf {b : ℕ} (w : Fin b → ℕ) (s : List α) (k : Fin b) : List α :=
  (s.drop (blockStart w k)).take (w k)

theorem blockStart_zero {b : ℕ} (w : Fin (b + 1) → ℕ) : blockStart w 0 = 0 := by
  simp [blockStart]

theorem blockStart_succ {b : ℕ} (w : Fin (b + 1) → ℕ) (k : Fin b) :
    blockStart w k.succ = w 0 + blockStart (Fin.tail w) k := by
  simp [blockStart, List.ofFn_succ]
  rfl

theorem blockStart_add_le {b : ℕ} (w : Fin b → ℕ) (k : Fin b) :
    blockStart w k + w k ≤ ∑ j, w j := by
  have h1 : ((List.ofFn w).take (k + 1)).sum = blockStart w k + w k := by
    rw [List.sum_take_succ _ _ (by simp)]
    simp [blockStart]
  have h2 := List.sum_take_add_sum_drop (List.ofFn w) (k + 1)
  rw [Fin.sum_ofFn] at h2
  omega

theorem blockOf_zero {b : ℕ} (w : Fin (b + 1) → ℕ) (s : List α) :
    blockOf w s 0 = s.take (w 0) := by
  simp [blockOf, blockStart_zero]

theorem blockOf_succ {b : ℕ} (w : Fin (b + 1) → ℕ) (s : List α) (k : Fin b) :
    blockOf w s k.succ = blockOf (Fin.tail w) (s.drop (w 0)) k := by
  simp [blockOf, blockStart_succ, List.drop_drop, Fin.tail]

theorem length_blockOf {b : ℕ} (w : Fin b → ℕ) {s : List α} (hs : s.length = ∑ j, w j)
    (k : Fin b) : (blockOf w s k).length = w k := by
  have := blockStart_add_le w k
  simp only [blockOf, List.length_take, List.length_drop]
  omega

/-! ### Patterns -/

/-- **Pattern over a block partition.** For block widths `w : Fin b → ℕ`, a pattern of length
`k` consists of block indices `block 0 < block 1 < ⋯ < block (k - 1)` in `Fin b`, numbered from
`0`, and, for each `t < k`, a word `word t` of length `w (block t)`. -/
structure Pattern (α : Type*) {b : ℕ} (w : Fin b → ℕ) (k : ℕ) where
  /-- The block indices of the pattern. -/
  block : Fin k → Fin b
  /-- The block indices strictly increase. -/
  strictMono_block : StrictMono block
  /-- The word of the pattern at each of its blocks. -/
  word : Fin k → List α
  /-- Each word is as long as its block. -/
  length_word : ∀ t, (word t).length = w (block t)

/-- **A pattern matching a string with offsets.** Let `w : Fin b → ℕ` be block widths, block `i`
starting at position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`). A
pattern `X` of length `k` matches a list `s` with integer offsets `p : Fin k → ℤ` when, for every
`t < k`, the number `q (X.block t) + p t` is a position `n ≥ 0` and the `w (X.block t)` entries
of `s` from position `n` exist and spell the word `X.word t`. -/
def Pattern.Matches {b k : ℕ} {w : Fin b → ℕ} (X : Pattern α w k) (s : List α)
    (p : Fin k → ℤ) : Prop :=
  ∀ t, ∃ n : ℕ, (n : ℤ) = blockStart w (X.block t) + p t ∧
    (s.drop n).take (w (X.block t)) = X.word t

/-! ### Counting the columns of an alignment -/

-- The columns of an alignment that pair a gap with a letter: the gaps in the first string.
def gapsFirst (A : Alignment α) : ℕ := A.countP fun c => c.1.isNone && c.2.isSome

-- The columns of an alignment that pair a letter with a gap: the gaps in the second string.
def gapsSecond (A : Alignment α) : ℕ := A.countP fun c => c.1.isSome && c.2.isNone

-- Whether a column pairs two letters that the equality test reports different.
def isMismatch [BEq α] : Option α × Option α → Bool
  | (some a, some b) => !(a == b)
  | _ => false

-- The columns of an alignment that pair two different letters.
def mismatches [BEq α] (A : Alignment α) : ℕ := A.countP isMismatch

theorem gapColumns_eq (A : Alignment α) : gapColumns A = gapsFirst A + gapsSecond A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    rcases c with ⟨_ | a, _ | b⟩ <;>
      simp only [gapColumns, gapsFirst, gapsSecond, List.countP_cons, ih] <;> simp <;> omega

theorem gapColumns_append (A B : Alignment α) :
    gapColumns (A ++ B) = gapColumns A + gapColumns B := by
  simp only [gapColumns_eq, gapsFirst, gapsSecond, List.countP_append]
  omega

-- The unit-cost score of an alignment is minus its number of mismatch and gap columns.
theorem alignmentScore_unit [BEq α] (A : Alignment α) :
    alignmentScore (fun a b => if a == b then 0 else -1) (-1) A =
      -((mismatches A + gapColumns A : ℕ) : ℤ) := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    rw [show c :: A = [c] ++ A from rfl, alignmentScore_append, ih]
    rcases c with ⟨_ | a, _ | b⟩
    · simp [alignmentScore, columnScore, mismatches, isMismatch, gapColumns]
    · simp [alignmentScore, columnScore, mismatches, isMismatch, gapColumns]
      omega
    · simp [alignmentScore, columnScore, mismatches, isMismatch, gapColumns]
      omega
    · by_cases h : a == b
      · simp [alignmentScore, columnScore, mismatches, isMismatch, gapColumns, h]
      · simp [alignmentScore, columnScore, mismatches, isMismatch, gapColumns, h]
        omega

-- The lengths of the two rows of an alignment.
theorem length_fst_of_isAlignment {A : Alignment α} {s t : List α} (h : IsAlignment A s t) :
    s.length = (A.countP fun c => c.1.isSome && c.2.isSome) + gapsSecond A := by
  obtain ⟨hnn, rfl, -⟩ := h
  induction A with
  | nil => rfl
  | cons c A ih =>
    have := ih (fun c hc => hnn c (by simp [hc]))
    rcases c with ⟨_ | a, _ | b⟩
    · exact absurd rfl (hnn _ (by simp))
    · simp [gapsSecond] at this ⊢
      omega
    · simp [gapsSecond] at this ⊢
      omega
    · simp [gapsSecond] at this ⊢
      omega

theorem length_snd_of_isAlignment {A : Alignment α} {s t : List α} (h : IsAlignment A s t) :
    t.length = (A.countP fun c => c.1.isSome && c.2.isSome) + gapsFirst A := by
  obtain ⟨hnn, -, rfl⟩ := h
  induction A with
  | nil => rfl
  | cons c A ih =>
    have := ih (fun c hc => hnn c (by simp [hc]))
    rcases c with ⟨_ | a, _ | b⟩
    · exact absurd rfl (hnn _ (by simp))
    · simp [gapsFirst] at this ⊢
      omega
    · simp [gapsFirst] at this ⊢
      omega
    · simp [gapsFirst] at this ⊢
      omega

-- An alignment of strings of equal length has as many gaps in each of them.
theorem gapsFirst_eq_gapsSecond {A : Alignment α} {s t : List α}
    (h : IsAlignment A s t) (hst : s.length = t.length) : gapsFirst A = gapsSecond A := by
  have h1 := length_fst_of_isAlignment h
  have h2 := length_snd_of_isAlignment h
  omega

-- An alignment without mismatch or gap columns aligns a string with itself.
theorem eq_of_isAlignment_of_mismatches_add_gapColumns_eq_zero [BEq α] [LawfulBEq α]
    {A : Alignment α} {s t : List α} (h : IsAlignment A s t)
    (h0 : mismatches A + gapColumns A = 0) : t = s := by
  obtain ⟨hnn, rfl, rfl⟩ := h
  induction A with
  | nil => rfl
  | cons c A ih =>
    rcases c with ⟨_ | a, _ | b⟩
    · exact absurd rfl (hnn _ (by simp))
    · simp [gapColumns] at h0
    · simp [gapColumns] at h0
    · have hab : a = b := by
        by_contra hab
        simp [mismatches, isMismatch, hab] at h0
      subst hab
      have h0' : mismatches A + gapColumns A = 0 := by
        simpa [mismatches, isMismatch, gapColumns] using h0
      simp [ih h0' (fun c hc => hnn c (by simp [hc]))]

/-! ### Cutting an alignment along the blocks of its first string -/

-- An alignment of `x ++ y` with `t` is an alignment of `x` with a prefix of `t`, followed by one
-- of `y` with the rest of `t`.
theorem exists_split_of_isAlignment {A : Alignment α} {x y t : List α}
    (h : IsAlignment A (x ++ y) t) :
    ∃ A₁ A₂ u v, A = A₁ ++ A₂ ∧ t = u ++ v ∧ IsAlignment A₁ x u ∧ IsAlignment A₂ y v := by
  induction A generalizing x t with
  | nil =>
    obtain ⟨-, h1, h2⟩ := h
    have hx : x = [] := by
      have := congrArg List.length h1
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := by
      have := congrArg List.length h1
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy
    exact ⟨[], [], [], [], rfl, by simpa using h2.symm, ⟨by simp, rfl, rfl⟩, ⟨by simp, rfl, rfl⟩⟩
  | cons c A ih =>
    obtain ⟨hnn, h1, h2⟩ := h
    have hnnA : ∀ c ∈ A, c ≠ (none, none) := fun c hc => hnn c (by simp [hc])
    cases x with
    | nil =>
      exact ⟨[], c :: A, [], t, rfl, rfl, ⟨by simp, rfl, rfl⟩, ⟨hnn, by simpa using h1, h2⟩⟩
    | cons a x =>
      rcases c with ⟨_ | a', c2⟩
      · rcases c2 with _ | b'
        · exact absurd rfl (hnn _ (by simp))
        · simp only [List.filterMap_cons] at h1 h2
          obtain ⟨A₁, A₂, u, v, rfl, huv, ⟨hnn₁, h₁, h₁'⟩, h₂⟩ :=
            ih (x := a :: x) (t := A.filterMap Prod.snd) ⟨hnnA, h1, rfl⟩
          refine ⟨(none, some b') :: A₁, A₂, b' :: u, v, rfl, ?_, ⟨?_, ?_, ?_⟩, h₂⟩
          · rw [← h2, huv]
            rfl
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · simp
            · exact hnn₁ c hc
          · simpa using h₁
          · simp [h₁']
      · simp only [List.filterMap_cons, List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, h1⟩ := h1
        obtain ⟨A₁, A₂, u, v, rfl, huv, ⟨hnn₁, h₁, h₁'⟩, h₂⟩ :=
          ih (x := x) (t := A.filterMap Prod.snd) ⟨hnnA, h1, rfl⟩
        refine ⟨(some a', c2) :: A₁, A₂, c2.toList ++ u, v, rfl, ?_, ⟨?_, ?_, ?_⟩, h₂⟩
        · subst h2
          rcases c2 with _ | b' <;> simp [huv]
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp
          · exact hnn₁ c hc
        · simp [h₁]
        · rcases c2 with _ | b' <;> simp [h₁']

-- Cut an alignment of `s` with `t` into one alignment for each block of `s`, of that block with
-- a piece of `t`, the pieces making up `t` in order.
theorem exists_blocks_of_isAlignment : ∀ {b : ℕ} (w : Fin (b + 1) → ℕ) {A : Alignment α}
    {s t : List α}, IsAlignment A s t → s.length = ∑ j, w j →
    ∃ (As : Fin (b + 1) → Alignment α) (pieces : Fin (b + 1) → List α),
      A = (List.ofFn As).flatten ∧ t = (List.ofFn pieces).flatten ∧
        ∀ k, IsAlignment (As k) (blockOf w s k) (pieces k)
  | 0, w, A, s, t, h, hs => by
    refine ⟨fun _ => A, fun _ => t, by simp, by simp, fun k => ?_⟩
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    rw [blockOf_zero]
    have hs' : s.length ≤ w 0 := by simp at hs; omega
    rwa [List.take_of_length_le hs']
  | b + 1, w, A, s, t, h, hs => by
    have hsplit : s = s.take (w 0) ++ s.drop (w 0) := (List.take_append_drop _ _).symm
    rw [hsplit] at h
    obtain ⟨A₁, A₂, u, v, rfl, rfl, h₁, h₂⟩ := exists_split_of_isAlignment h
    have hs' : (s.drop (w 0)).length = ∑ j, Fin.tail w j := by
      rw [Fin.sum_univ_succ] at hs
      simp only [List.length_drop, Fin.tail]
      omega
    obtain ⟨As, pieces, rfl, rfl, hAs⟩ := exists_blocks_of_isAlignment (Fin.tail w) h₂ hs'
    refine ⟨Fin.cons A₁ As, Fin.cons u pieces, by simp [List.ofFn_succ], by simp [List.ofFn_succ],
      fun k => ?_⟩
    cases k using Fin.cases with
    | zero => simpa [blockOf_zero] using h₁
    | succ k =>
      rw [Fin.cons_succ, Fin.cons_succ, blockOf_succ]
      exact hAs k

-- The number of columns passing a test, over consecutive alignments.
theorem countP_flatten_ofFn {b : ℕ} (P : Option α × Option α → Bool) (As : Fin b → Alignment α) :
    ((List.ofFn As).flatten).countP P = ∑ k, (As k).countP P := by
  rw [List.countP_flatten, List.map_ofFn, Fin.sum_ofFn]
  rfl

-- In a concatenation of lists, the entries from the end of the first `i` lists start with list
-- `i`.
theorem take_drop_flatten (l : List (List α)) (i : ℕ) (hi : i < l.length) :
    ((l.flatten).drop ((l.take i).flatten.length)).take (l[i].length) = l[i] := by
  have h : l.flatten = (l.take i).flatten ++ (l[i] ++ (l.drop (i + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
    rw [List.flatten_append, List.flatten_cons]
  rw [h, List.drop_left, List.take_left]

-- The total length of the first `k` of the lists `L 0, L 1, …`.
theorem length_flatten_take_ofFn {b : ℕ} (L : Fin b → List α) (k : ℕ) :
    ((List.ofFn L).take k).flatten.length = ∑ j with j.val < k, (L j).length := by
  rw [List.length_flatten, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  rfl

theorem blockStart_eq_sum {b : ℕ} (w : Fin b → ℕ) (k : Fin b) :
    blockStart w k = ∑ j : Fin b with j.val < k.val, w j := by
  rw [blockStart, List.sum_take_ofFn]

/-! ### Exactly copied blocks of an alignment -/

-- An alignment of `s` with `t` that has at most `d < b` mismatch and gap columns copies at least
-- `b - d` of the `b` blocks of `s` exactly into `t`, each at an offset between minus the number
-- of gaps in `t` and the number of gaps in `s`.
theorem exists_pattern_of_isAlignment [BEq α] [LawfulBEq α] {b d : ℕ} (w : Fin b → ℕ)
    {A : Alignment α} {s t : List α} (hA : IsAlignment A s t) (hs : s.length = ∑ j, w j)
    (hE : mismatches A + gapColumns A ≤ d) (hdb : d < b) :
    ∃ X : Pattern α w (b - d), X.Matches s 0 ∧ ∃ p : Fin (b - d) → ℤ,
      (∀ m, -(gapsSecond A : ℤ) ≤ p m ∧ p m ≤ gapsFirst A) ∧ X.Matches t p := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨As, pieces, rfl, rfl, hAs⟩ := exists_blocks_of_isAlignment w hA hs
  set E : Fin (b + 1) → ℕ := fun k => mismatches (As k) + gapColumns (As k) with hEdef
  have hEsum : ∑ k, E k = mismatches (List.ofFn As).flatten + gapColumns (List.ofFn As).flatten := by
    simp only [hEdef, Finset.sum_add_distrib, gapColumns_eq, mismatches, gapsFirst, gapsSecond,
      countP_flatten_ofFn]
  set G := Finset.univ.filter (fun k => E k = 0) with hGdef
  have hbad : (Finset.univ.filter (fun k => ¬E k = 0)).card ≤ d := by
    calc (Finset.univ.filter (fun k => ¬E k = 0)).card
        = ∑ k ∈ Finset.univ.filter (fun k => ¬E k = 0), 1 := by simp
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬E k = 0), E k :=
        Finset.sum_le_sum fun k hk => by
          have := (Finset.mem_filter.mp hk).2
          omega
      _ ≤ ∑ k, E k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ d := hEsum ▸ hE
  have hG : b + 1 - d ≤ G.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => E k = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have : G.card + (Finset.univ.filter (fun k => ¬E k = 0)).card = b + 1 := hcard
    omega
  obtain ⟨T, hTG, hT⟩ := Finset.exists_subset_card_eq hG
  set y := T.orderEmbOfFin hT with hydef
  have hgood : ∀ k ∈ G, pieces k = blockOf w s k := fun k hk =>
    eq_of_isAlignment_of_mismatches_add_gapColumns_eq_zero (hAs k) (Finset.mem_filter.mp hk).2
  have hyG : ∀ m, y m ∈ G := fun m => hTG (T.orderEmbOfFin_mem hT m)
  set P : Fin (b + 1) → ℕ := fun k => ((List.ofFn pieces).take k).flatten.length with hPdef
  let X : Pattern α w (b + 1 - d) :=
    ⟨y, y.strictMono, fun m => blockOf w s (y m), fun m => length_blockOf w hs _⟩
  have hXs : X.Matches s 0 := fun m => ⟨blockStart w (y m), by simp [X], rfl⟩
  refine ⟨X, hXs, fun m => (P (y m) : ℤ) - blockStart w (y m), fun m => ?_, fun m =>
    ⟨P (y m), by simp [X], ?_⟩⟩
  · -- the offset of a block is the number of gaps in `s` minus that in `t` before it
    have hlen : ∀ j, ((pieces j).length : ℤ) - w j = gapsFirst (As j) - gapsSecond (As j) := by
      intro j
      have h1 := length_fst_of_isAlignment (hAs j)
      have h2 := length_snd_of_isAlignment (hAs j)
      rw [length_blockOf w hs] at h1
      omega
    have hoff : (P (y m) : ℤ) - blockStart w (y m) =
        ∑ j with j.val < (y m).val, ((gapsFirst (As j) : ℤ) - gapsSecond (As j)) := by
      simp only [hPdef, length_flatten_take_ofFn, blockStart_eq_sum]
      push_cast
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hlen j
    have hF : ∑ j with j.val < (y m).val, (gapsFirst (As j) : ℤ) ≤
        (gapsFirst (List.ofFn As).flatten : ℤ) := by
      rw [gapsFirst, countP_flatten_ofFn]
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    have hS : ∑ j with j.val < (y m).val, (gapsSecond (As j) : ℤ) ≤
        (gapsSecond (List.ofFn As).flatten : ℤ) := by
      rw [gapsSecond, countP_flatten_ofFn]
      push_cast
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    have hF0 : 0 ≤ ∑ j with j.val < (y m).val, (gapsFirst (As j) : ℤ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hS0 : 0 ≤ ∑ j with j.val < (y m).val, (gapsSecond (As j) : ℤ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    show _ ≤ (P (y m) : ℤ) - blockStart w (y m) ∧ (P (y m) : ℤ) - blockStart w (y m) ≤ _
    rw [hoff, Finset.sum_sub_distrib]
    constructor <;> linarith
  · -- the block sits in `t` at the end of the pieces before it
    have hpiece := hgood _ (hyG m)
    have h := take_drop_flatten (List.ofFn pieces) (y m) (by simp)
    simp only [List.getElem_ofFn] at h
    rw [hpiece, length_blockOf w hs] at h
    simpa [X, hPdef, hpiece] using h

/-! ### Unit-cost neighbours -/

-- An optimal alignment for the unit-cost edit distance has as many mismatch and gap columns as
-- the distance.
theorem exists_isAlignment_editDistance [BEq α] [LawfulBEq α] (s t : List α) :
    ∃ A : Alignment α, IsAlignment A s t ∧
      mismatches A + gapColumns A = (editDistance s t).ret.distance := by
  obtain ⟨A, hA, hscore⟩ :=
    exists_alignmentScore_eq_nwScore (fun a b => if a == b then 0 else -1) (-1) s t
  refine ⟨A, hA, ?_⟩
  have h1 := editDistance_distance_eq_neg_nwScore s t
  rw [← hscore, alignmentScore_unit] at h1
  omega

-- The block-chain lemma for the unit-cost edit distance.
theorem exists_pattern_of_editDistance_le [BEq α] [LawfulBEq α] {ℓ d b : ℕ} (w : Fin b → ℕ)
    (hw : ∑ j, w j = ℓ) {s t : List α} (hs : s.length = ℓ) (ht : t.length = ℓ)
    (hst : (editDistance s t).ret.distance ≤ d) (hdb : d < b) :
    ∃ X : Pattern α w (b - d), X.Matches s 0 ∧ ∃ p : Fin (b - d) → ℤ,
      (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ)) ∧ X.Matches t p := by
  obtain ⟨A, hA, hcount⟩ := exists_isAlignment_editDistance s t
  obtain ⟨X, hXs, p, hp, hXt⟩ :=
    exists_pattern_of_isAlignment w hA (by omega) (hcount ▸ hst) hdb
  have hg := gapsFirst_eq_gapsSecond hA (by omega)
  have hgap := gapColumns_eq A
  have hle : gapsFirst A ≤ d / 2 := by omega
  refine ⟨X, hXs, p, fun m => ?_, hXt⟩
  have := hp m
  constructor <;> omega

/-! ### Affine gap costs -/

-- The gap openings of an alignment read from a gap state: the gap columns that do not continue a
-- run of gaps in the same row.
def gapOpeningsFrom : Alignment α → GapState → ℕ
  | [], _ => 0
  | (some _, some _) :: A, _ => gapOpeningsFrom A .none
  | (some _, none) :: A, prev => (if prev = .gapX then 0 else 1) + gapOpeningsFrom A .gapX
  | (none, some _) :: A, prev => (if prev = .gapY then 0 else 1) + gapOpeningsFrom A .gapY
  | (none, none) :: A, _ => gapOpeningsFrom A .none

/-- **Gap openings of an alignment.** The number of gap openings of an alignment is the number of
its columns that pair a letter of one row with a gap in the other and whose preceding column, if
any, does not pair a letter of the same row with a gap: one opening for each maximal run of
consecutive gaps in one row. -/
def gapOpenings (A : Alignment α) : ℕ := gapOpeningsFrom A .none

/-- **Affine gap cost of an alignment.** Over a type with a Boolean equality test, the affine gap
cost of an alignment with real costs `γo` per gap opening and `γe` per gap position is
`f + gₒ γo + gₑ γe`, where `f` is the number of columns pairing two letters that the test reports
different, `gₒ` the number of gap openings and `gₑ` the number of columns pairing a letter with
a gap. -/
noncomputable def affineCost [BEq α] (γo γe : ℝ) (A : Alignment α) : ℝ :=
  mismatches A + gapOpenings A * γo + gapColumns A * γe

-- Each row that has a gap contributes a gap opening.
theorem min_one_add_min_one_le_gapOpeningsFrom (A : Alignment α) (prev : GapState) :
    min 1 (gapsSecond A) + min 1 (gapsFirst A) ≤ gapOpeningsFrom A prev +
      (if prev = .gapX then min 1 (gapsSecond A) else 0) +
      (if prev = .gapY then min 1 (gapsFirst A) else 0) := by
  induction A generalizing prev with
  | nil => simp [gapsFirst, gapsSecond]
  | cons c A ih =>
    rcases c with ⟨_ | a, _ | b⟩
    · have := ih .none
      simp only [gapOpeningsFrom, gapsFirst, gapsSecond, List.countP_cons] at this ⊢
      cases prev <;> simp at this ⊢ <;> omega
    · have := ih .gapY
      simp only [gapOpeningsFrom, gapsFirst, gapsSecond, List.countP_cons] at this ⊢
      cases prev <;> simp at this ⊢ <;> omega
    · have := ih .gapX
      simp only [gapOpeningsFrom, gapsFirst, gapsSecond, List.countP_cons] at this ⊢
      cases prev <;> simp at this ⊢ <;> omega
    · have := ih .none
      simp only [gapOpeningsFrom, gapsFirst, gapsSecond, List.countP_cons] at this ⊢
      cases prev <;> simp at this ⊢ <;> omega

-- An alignment with gaps in both rows has at least two gap openings.
theorem two_le_gapOpenings {A : Alignment α} (h₁ : 0 < gapsFirst A) (h₂ : 0 < gapsSecond A) :
    2 ≤ gapOpenings A := by
  have := min_one_add_min_one_le_gapOpeningsFrom A .none
  simp only [reduceCtorEq, ite_false, add_zero] at this
  rw [gapOpenings]
  omega

-- The affine-gap facts and the block-chain lemma for affine gap costs.
theorem blockChain_affine [BEq α] [LawfulBEq α] {ℓ d b : ℕ} (w : Fin b → ℕ)
    (hw : ∑ j, w j = ℓ) {s t : List α} (hs : s.length = ℓ) (ht : t.length = ℓ)
    {A : Alignment α} (hA : IsAlignment A s t) (γo γe : ℝ) :
    gapsFirst A = gapsSecond A ∧ gapColumns A = 2 * gapsFirst A ∧
      (0 < gapsFirst A → 2 ≤ gapOpenings A) ∧
      (0 ≤ γo → affineCost γo γe A ≤ d → 0 < gapsFirst A →
        2 * (gapsFirst A : ℝ) * γe ≤ d - 2 * γo) ∧
      (0 ≤ γo → 1 ≤ γe → affineCost γo γe A ≤ d → d < b →
        ∃ X : Pattern α w (b - d), X.Matches s 0 ∧ ∃ p : Fin (b - d) → ℤ,
          (∀ m, |p m| ≤ max 0 ⌊(d - 2 * γo) / (2 * γe)⌋) ∧ X.Matches t p ∧
          (gapsFirst A = 0 → ∀ m, p m = 0)) := by
  have hg := gapsFirst_eq_gapsSecond hA (by omega)
  have hgap : gapColumns A = 2 * gapsFirst A := by rw [gapColumns_eq]; omega
  have hopen : 0 < gapsFirst A → 2 ≤ gapOpenings A := fun h => two_le_gapOpenings h (hg ▸ h)
  have hineq : 0 ≤ γo → affineCost γo γe A ≤ d → 0 < gapsFirst A →
      2 * (gapsFirst A : ℝ) * γe ≤ d - 2 * γo := by
    intro hγo hcost hpos
    have h2 : (2 : ℝ) ≤ gapOpenings A := by exact_mod_cast hopen hpos
    have hf : (0 : ℝ) ≤ mismatches A := by positivity
    have hcast : (gapColumns A : ℝ) = 2 * gapsFirst A := by exact_mod_cast hgap
    unfold affineCost at hcost
    rw [hcast] at hcost
    nlinarith
  refine ⟨hg, hgap, hopen, hineq, fun hγo hγe hcost hdb => ?_⟩
  -- with `γe ≥ 1`, the alignment has at most `d` mismatch and gap columns
  have hE : mismatches A + gapColumns A ≤ d := by
    have h1 : ((mismatches A + gapColumns A : ℕ) : ℝ) ≤ d := by
      unfold affineCost at hcost
      have : (0 : ℝ) ≤ gapOpenings A * γo := by positivity
      have : (gapColumns A : ℝ) ≤ gapColumns A * γe := by
        nlinarith [(by positivity : (0 : ℝ) ≤ gapColumns A)]
      push_cast
      linarith
    exact_mod_cast h1
  obtain ⟨X, hXs, p, hp, hXt⟩ := exists_pattern_of_isAlignment w hA (by omega) hE hdb
  have hbound : (gapsFirst A : ℤ) ≤ max 0 ⌊(d - 2 * γo) / (2 * γe)⌋ := by
    rcases Nat.eq_zero_or_pos (gapsFirst A) with h0 | hpos
    · simp [h0]
    · refine le_max_of_le_right (Int.le_floor.mpr ?_)
      rw [le_div_iff₀ (by linarith)]
      have := hineq hγo hcost hpos
      push_cast
      linarith
  refine ⟨X, hXs, p, fun m => ?_, hXt, fun h0 m => ?_⟩
  · have := hp m
    rw [abs_le]
    constructor <;> omega
  · have := hp m
    omega

end Cslib.Bioinformatics.Filtering.BlockChain
