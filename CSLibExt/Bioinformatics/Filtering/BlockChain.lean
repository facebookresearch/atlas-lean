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
public import CSLibExt.Algorithms.Lean.DynamicProgramming.BandedEditDistance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The block-chain lemma for edit-distance neighbours

SlideSort (Shimizu and Tsuda 2011) finds all pairs of strings of a common length `ℓ` within
unit-cost edit distance `d` of each other, the neighbours. It cuts the positions `0, …, ℓ - 1`
into `b` consecutive blocks of widths `w 0, …, w (b - 1)`, block `i` starting at
`q i = w 0 + ⋯ + w (i - 1)`, and searches for patterns: increasing block indices
`y 0 < ⋯ < y (k - 1)` with a word of length `w (y m)` for each `m`, which match a string with
integer offsets `p` when each word occurs at position `q (y m) + p m`. The block-chain lemma says
that for `b > d` two neighbours share a pattern of `b - d` blocks, matching one of them with all
offsets `0` and the other with offsets of absolute value at most `⌊d / 2⌋`: an optimal alignment
has at most `d` mismatch and gap columns, so it copies at least `b - d` blocks exactly, and as many
gaps in each string, at most `⌊d / 2⌋`, so it shifts no block by more than that.

Strings are lists over a type with a Boolean equality test that agrees with equality; positions,
blocks and the entries of patterns are numbered from `0`, and block widths may be `0`.

## Main definitions

* `Pattern`, `Pattern.Matches`: patterns over a block partition and matching with offsets.
* `IsCanonicalMatch`: the canonical match of two strings, their lexicographically smallest pair
  `(y, p)` of blocks and offsets, compared on the blocks first.
* `canonicalCheck`: deciding canonicity in the cost monad `TimeM`.
* `gapOpenings`, `affineCost`: gap openings and the affine gap cost `f + gₒ γo + gₑ γe` of an
  alignment.

## Main results

* `block_chain_lemma`: the block-chain lemma (Theorem 1 of the source); every neighbour pair of a
  collection is a pair sharing such a pattern; pruning the pattern tree at patterns matched by
  fewer than two strings, or by none with all offsets `0`, loses no such pair; the banded
  verification `bandedEditDistance` decides neighbourhood with `(ℓ + 1)(2 d + 1)` operations;
  neighbours have exactly one canonical match, and `canonicalCheck` decides canonicity with at most
  `2 d ℓ` operations; and, for affine gap costs with `γo ≥ 0`, the gap counts of an alignment of
  strings of equal length, the bound `2 g γe ≤ d - 2 γo`, and, for `γe ≥ 1`, the block-chain lemma
  with offsets of absolute value at most `max(0, ⌊(d - 2 γo) / (2 γe)⌋)`.

## Implementation notes

* An optimal unit-cost alignment comes from `exists_alignmentScore_eq_nwScore` and
  `editDistance_distance_eq_neg_nwScore`, and is cut into one alignment per block of the first
  string. A block whose alignment has no mismatch or gap column is copied exactly, at an offset
  between minus the number of gaps in the second string and the number of gaps in the first.
* For affine gap costs the pattern needs `γe ≥ 1`, which bounds the number of mismatch and gap
  columns by `d`: with `γe < 1` a long run of deletions can cover more than `d` blocks, and the
  tests give two strings with an alignment of cost `d` that share no pattern of `b - d` blocks.
  The bound `2 g γe ≤ d - 2 γo` needs only `γo ≥ 0`.
* The cost model of `canonicalCheck` charges one operation per entry compared; that of
  `bandedEditDistance` one per band position.
* The enumeration of the pattern tree in depth-first order and the radix sort that groups equal
  block contents are not modelled: the facts above, pruning included, are what their correctness
  needs.

## References

* K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*,
  Bioinformatics 27(4) (2011), 464–470, Section 2 (Theorem 1), Sections 2.1–2.2 (pattern growth,
  canonical matches, Eq. (2)) and Section 2.3 (gap costs, Eq. (3)),
  <https://doi.org/10.1093/bioinformatics/btq677>.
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

private theorem blockStart_zero {b : ℕ} (w : Fin (b + 1) → ℕ) : blockStart w 0 = 0 := by
  simp [blockStart]

private theorem blockStart_succ {b : ℕ} (w : Fin (b + 1) → ℕ) (k : Fin b) :
    blockStart w k.succ = w 0 + blockStart (Fin.tail w) k := by
  simp [blockStart, List.ofFn_succ]
  rfl

private theorem blockStart_add_le {b : ℕ} (w : Fin b → ℕ) (k : Fin b) :
    blockStart w k + w k ≤ ∑ j, w j := by
  have h1 : ((List.ofFn w).take (k + 1)).sum = blockStart w k + w k := by
    rw [List.sum_take_succ _ _ (by simp)]
    simp [blockStart]
  have h2 := List.sum_take_add_sum_drop (List.ofFn w) (k + 1)
  rw [Fin.sum_ofFn] at h2
  omega

private theorem blockOf_zero {b : ℕ} (w : Fin (b + 1) → ℕ) (s : List α) :
    blockOf w s 0 = s.take (w 0) := by
  simp [blockOf, blockStart_zero]

private theorem blockOf_succ {b : ℕ} (w : Fin (b + 1) → ℕ) (s : List α) (k : Fin b) :
    blockOf w s k.succ = blockOf (Fin.tail w) (s.drop (w 0)) k := by
  simp [blockOf, blockStart_succ, List.drop_drop, Fin.tail]

private theorem length_blockOf {b : ℕ} (w : Fin b → ℕ) {s : List α} (hs : s.length = ∑ j, w j)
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

-- The first `j` blocks of a pattern, with their words.
def Pattern.take {b k : ℕ} {w : Fin b → ℕ} (X : Pattern α w k) (j : ℕ) (hj : j ≤ k) :
    Pattern α w j where
  block m := X.block (Fin.castLE hj m)
  strictMono_block := X.strictMono_block.comp (Fin.strictMono_castLE hj)
  word m := X.word (Fin.castLE hj m)
  length_word _ := X.length_word _

-- A pattern that matches a string matches it on its first `j` blocks.
theorem Pattern.Matches.take {b k : ℕ} {w : Fin b → ℕ} {X : Pattern α w k} {s : List α}
    {p : Fin k → ℤ} (h : X.Matches s p) (j : ℕ) (hj : j ≤ k) :
    (X.take j hj).Matches s fun m => p (Fin.castLE hj m) := fun _ => h _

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

private theorem gapColumns_eq (A : Alignment α) : gapColumns A = gapsFirst A + gapsSecond A := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    rcases c with ⟨_ | a, _ | b⟩ <;>
      simp only [gapColumns, gapsFirst, gapsSecond, List.countP_cons, ih] <;> simp <;> omega

private theorem gapColumns_append (A B : Alignment α) :
    gapColumns (A ++ B) = gapColumns A + gapColumns B := by
  simp only [gapColumns_eq, gapsFirst, gapsSecond, List.countP_append]
  omega

-- The unit-cost score of an alignment is minus its number of mismatch and gap columns.
private theorem alignmentScore_unit [BEq α] (A : Alignment α) :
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
private theorem length_fst_of_isAlignment {A : Alignment α} {s t : List α} (h : IsAlignment A s t) :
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

private theorem length_snd_of_isAlignment {A : Alignment α} {s t : List α} (h : IsAlignment A s t) :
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
private theorem gapsFirst_eq_gapsSecond {A : Alignment α} {s t : List α}
    (h : IsAlignment A s t) (hst : s.length = t.length) : gapsFirst A = gapsSecond A := by
  have h1 := length_fst_of_isAlignment h
  have h2 := length_snd_of_isAlignment h
  omega

-- An alignment without mismatch or gap columns aligns a string with itself.
private theorem eq_of_isAlignment_of_mismatches_add_gapColumns_eq_zero [BEq α] [LawfulBEq α]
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
private theorem exists_split_of_isAlignment {A : Alignment α} {x y t : List α}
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
private theorem exists_blocks_of_isAlignment : ∀ {b : ℕ} (w : Fin (b + 1) → ℕ) {A : Alignment α}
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
private theorem countP_flatten_ofFn {b : ℕ} (P : Option α × Option α → Bool)
    (As : Fin b → Alignment α) :
    ((List.ofFn As).flatten).countP P = ∑ k, (As k).countP P := by
  rw [List.countP_flatten, List.map_ofFn, Fin.sum_ofFn]
  rfl

-- In a concatenation of lists, the entries from the end of the first `i` lists start with list
-- `i`.
private theorem take_drop_flatten (l : List (List α)) (i : ℕ) (hi : i < l.length) :
    ((l.flatten).drop ((l.take i).flatten.length)).take (l[i].length) = l[i] := by
  have h : l.flatten = (l.take i).flatten ++ (l[i] ++ (l.drop (i + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
    rw [List.flatten_append, List.flatten_cons]
  rw [h, List.drop_left, List.take_left]

-- The total length of the first `k` of the lists `L 0, L 1, …`.
private theorem length_flatten_take_ofFn {b : ℕ} (L : Fin b → List α) (k : ℕ) :
    ((List.ofFn L).take k).flatten.length = ∑ j with j.val < k, (L j).length := by
  rw [List.length_flatten, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  rfl

private theorem blockStart_eq_sum {b : ℕ} (w : Fin b → ℕ) (k : Fin b) :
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
  have hEsum :
      ∑ k, E k = mismatches (List.ofFn As).flatten + gapColumns (List.ofFn As).flatten := by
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
    change _ ≤ (P (y m) : ℤ) - blockStart w (y m) ∧ (P (y m) : ℤ) - blockStart w (y m) ≤ _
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
private theorem exists_isAlignment_editDistance [BEq α] [LawfulBEq α] (s t : List α) :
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
any, does not pair a letter of the same row with a gap. -/
def gapOpenings (A : Alignment α) : ℕ := gapOpeningsFrom A .none

/-- **Affine gap cost of an alignment.** Over a type with a Boolean equality test, the affine gap
cost of an alignment with real costs `γo` per gap opening and `γe` per gap position is
`f + gₒ γo + gₑ γe`, where `f` is the number of columns pairing two letters that the test reports
different, `gₒ` the number of gap openings and `gₑ` the number of columns pairing a letter with
a gap. -/
noncomputable def affineCost [BEq α] (γo γe : ℝ) (A : Alignment α) : ℝ :=
  mismatches A + gapOpenings A * γo + gapColumns A * γe

-- With integer costs, the affine gap cost is minus the score `affineScoreAux` of
-- `AffineAlignment`, with substitution score `-1` for different letters, gap-open score
-- `-(γo + γe)` and gap-extend score `-γe`.
private theorem neg_affineScoreAux_eq [BEq α] (γo γe : ℤ) (A : Alignment α) (prev : GapState) :
    -affineScoreAux (fun a b => if a == b then 0 else -1) (-(γo + γe)) (-γe) A prev =
      mismatches A + gapOpeningsFrom A prev * γo + gapColumns A * γe := by
  induction A generalizing prev with
  | nil => simp [affineScoreAux, mismatches, gapOpeningsFrom, gapColumns]
  | cons c A ih =>
    rcases c with ⟨_ | a, _ | b⟩
    · simp only [affineScoreAux, gapOpeningsFrom, gapColumns]
      rw [ih]
      simp [mismatches, isMismatch]
    · simp only [affineScoreAux, gapOpeningsFrom, gapColumns, gapCost]
      rw [neg_add, ih]
      cases prev <;> simp [mismatches, isMismatch] <;> ring
    · simp only [affineScoreAux, gapOpeningsFrom, gapColumns, gapCost]
      rw [neg_add, ih]
      cases prev <;> simp [mismatches, isMismatch] <;> ring
    · simp only [affineScoreAux, gapOpeningsFrom, gapColumns]
      rw [neg_add, ih]
      by_cases h : a == b
      · simp [mismatches, isMismatch, h]
      · simp [mismatches, isMismatch, h]
        ring

-- With integer costs `γo` and `γe`, the affine gap cost is minus the Gotoh score `affineScore`
-- with gap-open score `-(γo + γe)` and gap-extend score `-γe`.
theorem affineCost_eq_neg_affineScore [BEq α] (γo γe : ℤ) (A : Alignment α) :
    affineCost γo γe A =
      ((-affineScore (fun a b => if a == b then 0 else -1) (-(γo + γe)) (-γe) A : ℤ) : ℝ) := by
  rw [affineScore, neg_affineScoreAux_eq, affineCost, gapOpenings]
  push_cast
  ring

-- Each row that has a gap contributes a gap opening.
private theorem min_one_add_min_one_le_gapOpeningsFrom (A : Alignment α) (prev : GapState) :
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
private theorem two_le_gapOpenings {A : Alignment α} (h₁ : 0 < gapsFirst A)
    (h₂ : 0 < gapsSecond A) :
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

/-! ### Canonical matches -/

-- Block `i` of `s` occurs in `t` at offset `r`: the `w i` letters of `t` from position
-- `blockStart w i + r` spell it.
def OccursAt {b : ℕ} (w : Fin b → ℕ) (s t : List α) (i : Fin b) (r : ℤ) : Prop :=
  ∃ n : ℕ, (n : ℤ) = blockStart w i + r ∧ (t.drop n).take (w i) = blockOf w s i

-- A match of `s` and `t`: strictly increasing blocks `y` of `s` that occur in `t` at offsets
-- `p` with `|p m| ≤ ⌊d / 2⌋`.
def IsMatch {b k : ℕ} (w : Fin b → ℕ) (d : ℕ) (s t : List α) (y : Fin k → Fin b)
    (p : Fin k → ℤ) : Prop :=
  StrictMono y ∧ (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ)) ∧
    ∀ m, OccursAt w s t (y m) (p m)

/-- **Canonical match of two strings.** Let `w : Fin b → ℕ` be block widths, block `i` starting
at position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`), and let
`d ∈ ℕ`. A match of lists `s` and `t` is a pair `(y, p)` of block indices
`y 0 < ⋯ < y (k - 1)` and integer offsets `p : Fin k → ℤ` with `|p m| ≤ ⌊d / 2⌋` such that, for
each `m < k`, `n = q (y m) + p m ≥ 0` and the entries of `t` at the positions
`n, …, n + w (y m) - 1` that exist are, in order, the entries of `s` at the positions
`q (y m), …, q (y m) + w (y m) - 1` that exist. The pair `(y, p)` is the canonical match when it
is a match and is lexicographically smallest among the matches of `s` and `t` with the same `k`,
compared first by `y`, as sequences of block indices, and then by `p`. -/
def IsCanonicalMatch {b k : ℕ} (w : Fin b → ℕ) (d : ℕ) (s t : List α) (y : Fin k → Fin b)
    (p : Fin k → ℤ) : Prop :=
  IsMatch w d s t y p ∧ ∀ y' p', IsMatch w d s t y' p' →
    toLex (toLex y, toLex p) ≤ toLex (toLex y', toLex p')

-- A match is the occurrence of the pattern of its blocks of `s`.
theorem isMatch_iff {b k d : ℕ} (w : Fin b → ℕ) (s t : List α) (y : Fin k → Fin b)
    (p : Fin k → ℤ) (hs : s.length = ∑ j, w j) :
    IsMatch w d s t y p ↔ ∃ X : Pattern α w k, X.block = y ∧ X.Matches s 0 ∧ X.Matches t p ∧
      ∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ) := by
  constructor
  · rintro ⟨hy, hp, ho⟩
    refine ⟨⟨y, hy, fun m => blockOf w s (y m), fun m => length_blockOf w hs _⟩, rfl,
      fun m => ⟨blockStart w (y m), by simp, rfl⟩, fun m => ?_, hp⟩
    obtain ⟨n, hn, h⟩ := ho m
    exact ⟨n, hn, h⟩
  · rintro ⟨X, rfl, hXs, hXt, hp⟩
    refine ⟨X.strictMono_block, hp, fun m => ?_⟩
    obtain ⟨n, hn, h⟩ := hXs m
    obtain ⟨n', hn', h'⟩ := hXt m
    have hnq : n = blockStart w (X.block m) := by simp at hn; omega
    subst hnq
    exact ⟨n', hn', h'.trans h.symm⟩

-- Matches are finitely many.
private theorem finite_isMatch {b k d : ℕ} (w : Fin b → ℕ) (s t : List α) :
    {yp : (Fin k → Fin b) × (Fin k → ℤ) | IsMatch w d s t yp.1 yp.2}.Finite := by
  refine ((Set.finite_univ (α := Fin k → Fin b)).prod
    (Set.Finite.pi' fun _ => Set.finite_Icc (-((d / 2 : ℕ) : ℤ)) ((d / 2 : ℕ) : ℤ))).subset ?_
  rintro ⟨y, p⟩ ⟨-, hp, -⟩
  exact ⟨Set.mem_univ _, fun m => Set.mem_Icc.mpr (hp m)⟩

-- Neighbours have exactly one canonical match.
theorem existsUnique_isCanonicalMatch [BEq α] [LawfulBEq α] {ℓ d b : ℕ} (w : Fin b → ℕ)
    (hw : ∑ j, w j = ℓ) {s t : List α} (hs : s.length = ℓ) (ht : t.length = ℓ)
    (hst : (editDistance s t).ret.distance ≤ d) (hdb : d < b) :
    ∃! yp : (Fin (b - d) → Fin b) × (Fin (b - d) → ℤ), IsCanonicalMatch w d s t yp.1 yp.2 := by
  obtain ⟨X, hXs, p, hp, hXt⟩ := exists_pattern_of_editDistance_le w hw hs ht hst hdb
  have hm : IsMatch w d s t X.block p :=
    (isMatch_iff w s t X.block p (by omega)).mpr ⟨X, rfl, hXs, hXt, hp⟩
  obtain ⟨yp, hyp, hmin⟩ := Set.exists_min_image _
    (fun yp : (Fin (b - d) → Fin b) × (Fin (b - d) → ℤ) => toLex (toLex yp.1, toLex yp.2))
    (finite_isMatch w s t) ⟨(X.block, p), hm⟩
  refine ⟨yp, ⟨hyp, fun y' p' hm' => hmin (y', p') hm'⟩, ?_⟩
  rintro ⟨y', p'⟩ ⟨hm', hmin'⟩
  have h1 := hmin' yp.1 yp.2 hyp
  have h2 := hmin (y', p') hm'
  have h := le_antisymm h1 h2
  simp only [toLex_inj, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

-- A match that skips a block `z` lying below one of its blocks, while block `z` occurs at an
-- allowed offset, is not the smallest: inserting `z` and dropping the last block gives a
-- lexicographically smaller match.
private theorem exists_lt_of_occursAt_skipped {b k d : ℕ} {w : Fin b → ℕ} {s t : List α}
    {y : Fin k → Fin b} {p : Fin k → ℤ} (hm : IsMatch w d s t y p) {z : Fin b}
    (hz : ∀ m, y m ≠ z) (hlt : ∃ m, z < y m) {r : ℤ}
    (hr : -((d / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ ((d / 2 : ℕ) : ℤ)) (hocc : OccursAt w s t z r) :
    ∃ y' p', IsMatch w d s t y' p' ∧ toLex (toLex y', toLex p') < toLex (toLex y, toLex p) := by
  classical
  obtain ⟨hy, hp, ho⟩ := hm
  have hne : (Finset.univ.filter fun m => z < y m).Nonempty := by
    obtain ⟨m, hm⟩ := hlt
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  set i := (Finset.univ.filter fun m => z < y m).min' hne with hidef
  have hzi : z < y i := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hbelow : ∀ j, j < i → y j < z := by
    intro j hj
    have hnot : ¬ z < y j := fun h =>
      absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (not_le.mpr hj)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hz j)
  have hprev : ∀ j : Fin k, i < j → j.val - 1 < k := fun j _ => by omega
  let y' : Fin k → Fin b := fun j =>
    if j < i then y j else if hj : j = i then z else y ⟨j.val - 1, by omega⟩
  let p' : Fin k → ℤ := fun j =>
    if j < i then p j else if hj : j = i then r else p ⟨j.val - 1, by omega⟩
  have hmono : ∀ a c : Fin k, a.val ≤ c.val → y a ≤ y c := fun a c h => hy.monotone h
  refine ⟨y', p', ⟨?_, fun j => ?_, fun j => ?_⟩, ?_⟩
  · have hy1 : ∀ j, j < i → y' j = y j := fun j hj => by simp [y', hj]
    have hy2 : y' i = z := by simp [y']
    have hy3 : ∀ j (hj : i < j), y' j = y ⟨j.val - 1, hprev j hj⟩ := fun j hj => by
      simp [y', not_lt.mpr hj.le, hj.ne']
    have hi3 : ∀ j (hj : i < j), z < y ⟨j.val - 1, hprev j hj⟩ := fun j hj =>
      hzi.trans_le (hmono i _ (by simp only; have : i.val < j.val := hj; omega))
    intro j₁ j₂ h12
    have h12' : j₁.val < j₂.val := h12
    rcases lt_trichotomy j₁ i with h1 | rfl | h1 <;>
      rcases lt_trichotomy j₂ i with h2 | rfl | h2
    · rw [hy1 _ h1, hy1 _ h2]; exact hy h12
    · rw [hy1 _ h1, hy2]; exact hbelow _ h1
    · rw [hy1 _ h1, hy3 _ h2]; exact (hbelow _ h1).trans (hi3 _ h2)
    · exact absurd (h12.trans h2) (lt_irrefl _)
    · exact absurd h12 (lt_irrefl _)
    · rw [hy2, hy3 _ h2]; exact hi3 _ h2
    · exact absurd (h1.trans (h12.trans h2)) (lt_irrefl _)
    · exact absurd (h1.trans h12) (lt_irrefl _)
    · rw [hy3 _ h1, hy3 _ h2]
      have : (i : ℕ) < j₁ := h1
      exact hy (show (⟨j₁.val - 1, hprev j₁ h1⟩ : Fin k) < ⟨j₂.val - 1, hprev j₂ h2⟩ by
        simp only [Fin.mk_lt_mk]; omega)
  · simp only [p']
    split_ifs
    · exact hp j
    · exact hr
    · exact hp _
  · simp only [y', p']
    split_ifs
    · exact ho j
    · exact hocc
    · exact ho _
  · rw [Prod.Lex.toLex_lt_toLex]
    left
    refine ⟨i, fun j hj => ?_, ?_⟩
    · have hj' : j < i := hj
      simp only [Pi.toLex_apply, y', hj', ↓reduceIte]
    · simp only [Pi.toLex_apply, y', lt_irrefl, ↓reduceIte, ↓reduceDIte]
      exact hzi

-- A match is canonical exactly when no block that it skips below one of its blocks occurs at an
-- allowed offset and none of its blocks occurs at a smaller allowed offset.
theorem isCanonicalMatch_iff {b k d : ℕ} {w : Fin b → ℕ} {s t : List α} {y : Fin k → Fin b}
    {p : Fin k → ℤ} (hm : IsMatch w d s t y p) :
    IsCanonicalMatch w d s t y p ↔
      (∀ z, (∀ m, y m ≠ z) → (∃ m, z < y m) → ∀ r, -((d / 2 : ℕ) : ℤ) ≤ r →
        r ≤ ((d / 2 : ℕ) : ℤ) → ¬ OccursAt w s t z r) ∧
      (∀ m r, -((d / 2 : ℕ) : ℤ) ≤ r → r < p m → ¬ OccursAt w s t (y m) r) := by
  constructor
  · rintro ⟨-, hmin⟩
    refine ⟨fun z hz hlt r hr1 hr2 hocc => ?_, fun m r hr hlt hocc => ?_⟩
    · obtain ⟨y', p', hm', hlt'⟩ := exists_lt_of_occursAt_skipped hm hz hlt ⟨hr1, hr2⟩ hocc
      exact absurd (hmin y' p' hm') (not_le.mpr hlt')
    · have hm' : IsMatch w d s t y (Function.update p m r) := by
        obtain ⟨hy, hp, ho⟩ := hm
        refine ⟨hy, fun j => ?_, fun j => ?_⟩
        · rcases eq_or_ne j m with rfl | hj
          · simp only [Function.update_self]
            exact ⟨hr, hlt.le.trans (hp j).2⟩
          · simp only [Function.update_of_ne hj]
            exact hp j
        · rcases eq_or_ne j m with rfl | hj
          · simpa using hocc
          · simp only [Function.update_of_ne hj]
            exact ho j
      have h := hmin y _ hm'
      rw [Prod.Lex.toLex_le_toLex] at h
      rcases h with h | ⟨-, h⟩
      · exact lt_irrefl _ h
      · exact absurd h (not_le.mpr (Pi.toLex_update_lt_self_iff.mpr hlt))
  · rintro ⟨h1, h2⟩
    refine ⟨hm, fun y' p' hm' => ?_⟩
    by_contra hcon
    rw [not_le, Prod.Lex.toLex_lt_toLex] at hcon
    rcases hcon with ⟨i, hi, hlt⟩ | ⟨heq, i, hi, hlt⟩
    · -- the first block where `y'` and `y` differ is skipped by `y`, below `y i`
      simp only [Pi.toLex_apply] at hi hlt
      refine h1 (y' i) (fun m hmi => ?_) ⟨i, hlt⟩ (p' i) (hm'.2.1 i).1 (hm'.2.1 i).2
        (hm'.2.2 i)
      rcases lt_trichotomy m i with h | rfl | h
      · have h3 := hm'.1 h
        rw [hi m h, hmi] at h3
        exact lt_irrefl _ h3
      · exact lt_irrefl _ (hmi ▸ hlt)
      · have h3 := hm.1 h
        rw [hmi] at h3
        exact lt_irrefl _ (hlt.trans h3)
    · -- the same blocks, with a smaller offset at the first place where the offsets differ
      simp only [toLex_inj] at heq
      subst heq
      simp only [Pi.toLex_apply] at hlt
      exact h2 i (p' i) (hm'.2.1 i).1 hlt (hm'.2.2 i)

/-! ### Checking canonicity -/

-- The offsets `-⌊d / 2⌋, …, ⌊d / 2⌋`, in increasing order.
def offsets (d : ℕ) : List ℤ :=
  (List.range (2 * (d / 2) + 1)).map fun i : ℕ => (i : ℤ) - ((d / 2 : ℕ) : ℤ)

theorem mem_offsets {d : ℕ} {r : ℤ} :
    r ∈ offsets d ↔ -((d / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ ((d / 2 : ℕ) : ℤ) := by
  simp only [offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(r + ((d / 2 : ℕ) : ℤ)).toNat, by omega, by omega⟩

private theorem length_offsets (d : ℕ) : (offsets d).length = 2 * (d / 2) + 1 := by
  simp [offsets]

-- Whether block `i` of `s` occurs in `t` at offset `r`, by comparing the two words.
def occursAtB [BEq α] {b : ℕ} (w : Fin b → ℕ) (s t : List α) (i : Fin b) (r : ℤ) : Bool :=
  decide (0 ≤ (blockStart w i : ℤ) + r) &&
    ((t.drop ((blockStart w i : ℤ) + r).toNat).take (w i) == blockOf w s i)

theorem occursAtB_iff [BEq α] [LawfulBEq α] {b : ℕ} (w : Fin b → ℕ) (s t : List α) (i : Fin b)
    (r : ℤ) : occursAtB w s t i r = true ↔ OccursAt w s t i r := by
  simp only [occursAtB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, OccursAt]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨_, Int.toNat_of_nonneg h0, h⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨by omega, ?_⟩
    rw [← hn]
    simpa using h

-- The pairs `(block, offset)` that a canonical match does not have: each block skipped below one
-- of the match's blocks with each allowed offset, then each block of the match with each allowed
-- offset smaller than its own.
def canonicalCandidates {b k : ℕ} (d : ℕ) (y : Fin k → Fin b) (p : Fin k → ℤ) :
    List (Fin b × ℤ) :=
  (((List.finRange b).filter fun z => decide (∀ m, y m ≠ z) && decide (∃ m, z < y m)).flatMap
      fun z => (offsets d).map fun r => (z, r)) ++
    (List.finRange k).flatMap fun m =>
      ((offsets d).filter fun r => decide (r < p m)).map fun r => (y m, r)

/-- **Canonicity check of a match.** Let `w : Fin b → ℕ` be block widths, block `i` starting at
position `q i = w 0 + ⋯ + w (i - 1)` (positions and blocks numbered from `0`), let `d ∈ ℕ` and
`h = ⌊d / 2⌋`, and let `s`, `t` be lists over a type with a Boolean equality test,
`y : Fin k → Fin b` block indices and `p : Fin k → ℤ` offsets. The check runs in the cost monad
`TimeM`. It goes through the pairs `(z, r)` of a block `z` that is no `y m` but lies below some
`y m` and an offset `-h ≤ r ≤ h`, and then through the pairs `(y m, r)` with `m < k` and
`-h ≤ r < p m`. For each pair it compares the entries of `s` at the positions
`q z, …, q z + w z - 1` that exist with those of `t` at the positions `n, …, n + w z - 1` that
exist, where `n = q z + r`, and charges `w z` operations, one per position compared; the
comparison succeeds when `n ≥ 0` and the test reports the two lists equal, entry by entry. The
check returns `true` exactly when no comparison succeeds. -/
def canonicalCheck [BEq α] {b k : ℕ} (w : Fin b → ℕ) (d : ℕ) (s t : List α) (y : Fin k → Fin b)
    (p : Fin k → ℤ) : TimeM ℕ Bool :=
  (canonicalCandidates d y p).foldlM (fun acc zr => do
    TimeM.tick (w zr.1)
    pure (acc && !occursAtB w s t zr.1 zr.2)) true

-- Value and cost of a fold that charges `cost x` for each element and checks that `test x` fails.
private theorem foldlM_tick_and {β : Type*} (l : List β) (cost : β → ℕ) (test : β → Bool)
    (acc : Bool) :
    (l.foldlM (fun acc x => do
        TimeM.tick (cost x)
        pure (acc && !test x)) acc : TimeM ℕ Bool) =
      ⟨acc && l.all (fun x => !test x), (l.map cost).sum⟩ := by
  induction l generalizing acc with
  | nil => simp; rfl
  | cons x l ih =>
    rw [List.foldlM_cons]
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.all_cons]
      cases acc <;> cases test x <;> simp
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.map_cons,
        List.sum_cons]
      omega

private theorem mem_canonicalCandidates {b k d : ℕ} {y : Fin k → Fin b} {p : Fin k → ℤ} {z : Fin b}
    {r : ℤ} : (z, r) ∈ canonicalCandidates d y p ↔
      ((∀ m, y m ≠ z) ∧ (∃ m, z < y m) ∧ -((d / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ ((d / 2 : ℕ) : ℤ)) ∨
        ∃ m, y m = z ∧ (-((d / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ ((d / 2 : ℕ) : ℤ)) ∧ r < p m := by
  simp only [canonicalCandidates, List.mem_append, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, List.mem_map,
    Prod.mk.injEq, mem_offsets]
  constructor
  · rintro (⟨z', ⟨hz, hlt⟩, r', hr, rfl, rfl⟩ | ⟨m, r', ⟨hr, hlt⟩, rfl, rfl⟩)
    · exact Or.inl ⟨hz, hlt, hr⟩
    · exact Or.inr ⟨m, rfl, hr, hlt⟩
  · rintro (⟨hz, hlt, hr⟩ | ⟨m, rfl, hr, hlt⟩)
    · exact Or.inl ⟨z, ⟨hz, hlt⟩, r, hr, rfl, rfl⟩
    · exact Or.inr ⟨m, r, ⟨hr, hlt⟩, rfl, rfl⟩

-- The sum over the entries of a filtered list of `Fin b`.
private theorem sum_map_filter {β : Type*} (l : List β) (P : β → Bool) (f : β → ℕ) :
    ((l.filter P).map f).sum = (l.map fun z => if P z = true then f z else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : P x = true
    · simp [h, ih]
    · simp [h, ih]

private theorem sum_map_flatMap {β γ : Type*} (l : List β) (f : β → List γ) (g : γ → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

-- The cost of a canonicity check is the number of entries it compares.
private theorem canonicalCheck_eq [BEq α] {b k : ℕ} (w : Fin b → ℕ) (d : ℕ) (s t : List α)
    (y : Fin k → Fin b) (p : Fin k → ℤ) :
    canonicalCheck w d s t y p = ⟨(canonicalCandidates d y p).all fun zr =>
      !occursAtB w s t zr.1 zr.2, ((canonicalCandidates d y p).map fun zr => w zr.1).sum⟩ := by
  rw [canonicalCheck, foldlM_tick_and]
  simp

-- Correctness and cost of the canonicity check: on a match it answers whether the match is
-- canonical, comparing at most `2 d ℓ` entries.
theorem canonicalCheck_spec [BEq α] [LawfulBEq α] {ℓ d b k : ℕ} (w : Fin b → ℕ)
    (hw : ∑ j, w j = ℓ) (hk : k + d = b) {s t : List α} {y : Fin k → Fin b} {p : Fin k → ℤ}
    (hm : IsMatch w d s t y p) :
    ((canonicalCheck w d s t y p).ret = true ↔ IsCanonicalMatch w d s t y p) ∧
      (canonicalCheck w d s t y p).time ≤ 2 * d * ℓ := by
  classical
  rw [canonicalCheck_eq]
  refine ⟨?_, ?_⟩
  · rw [isCanonicalMatch_iff hm]
    simp only [List.all_eq_true, Bool.not_eq_true', Prod.forall]
    constructor
    · intro h
      refine ⟨fun z hz hlt r hr1 hr2 hocc => ?_, fun m r hr hlt hocc => ?_⟩
      · have := h z r (mem_canonicalCandidates.mpr (Or.inl ⟨hz, hlt, hr1, hr2⟩))
        rw [← Bool.not_eq_true, occursAtB_iff] at this
        exact this hocc
      · have := h (y m) r (mem_canonicalCandidates.mpr
          (Or.inr ⟨m, rfl, ⟨hr, hlt.le.trans (hm.2.1 m).2⟩, hlt⟩))
        rw [← Bool.not_eq_true, occursAtB_iff] at this
        exact this hocc
    · rintro ⟨h1, h2⟩ z r hzr
      rw [← Bool.not_eq_true, occursAtB_iff]
      rcases mem_canonicalCandidates.mp hzr with ⟨hz, hlt, hr1, hr2⟩ | ⟨m, rfl, ⟨hr1, -⟩, hlt⟩
      · exact h1 z hz hlt r hr1 hr2
      · exact h2 m r hr1 hlt
  · obtain ⟨hy, hp, -⟩ := hm
    set h := d / 2 with hh
    -- the two parts of the cost
    have hsum : ((canonicalCandidates d y p).map fun zr => w zr.1).sum =
        (2 * h + 1) * ∑ z with ((∀ m, y m ≠ z) ∧ ∃ m, z < y m), w z +
          ∑ m, ((offsets d).filter fun r => decide (r < p m)).length * w (y m) := by
      simp only [canonicalCandidates, List.map_append, List.sum_append, sum_map_flatMap,
        List.map_map]
      congr 1
      · have this : ∀ z : Fin b,
            ((offsets d).map ((fun zr : Fin b × ℤ => w zr.1) ∘ fun r => (z, r))).sum =
              (2 * h + 1) * w z := fun z => by
          simp [Function.comp_def, length_offsets, hh]
        simp only [sum_map_filter, Bool.and_eq_true, decide_eq_true_eq, Finset.sum_filter,
          Fin.sum_univ_def, this]
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun z _ => ?_
        split_ifs <;> simp
      · simp only [Fin.sum_univ_def]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        simp [Function.comp_def]
    rw [hsum]
    -- the blocks of the match and the skipped blocks are disjoint
    have hinj : Function.Injective y := hy.injective
    set E := Finset.univ.filter fun z : Fin b => (∀ m, y m ≠ z) ∧ ∃ m, z < y m with hE
    have hY : ∑ m, w (y m) = ∑ z ∈ Finset.univ.image y, w z :=
      (Finset.sum_image fun a _ c _ h => hinj h).symm
    have hEsub : E ⊆ (Finset.univ.image y)ᶜ := by
      intro z hz
      simp only [hE, Finset.mem_filter] at hz
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact hz.2.1
    have htot : ∑ z ∈ E, w z + ∑ m, w (y m) ≤ ℓ := by
      rw [hY, ← hw, ← Finset.sum_compl_add_sum (Finset.univ.image y)]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hEsub) _
    -- each block of the match is compared at at most `2 h` smaller offsets
    have hcount : ∀ m, ((offsets d).filter fun r => decide (r < p m)).length ≤ 2 * h := by
      intro m
      have hlt : ((offsets d).filter fun r => decide (r < p m)).length < (offsets d).length := by
        rw [List.length_filter_lt_length_iff_exists]
        refine ⟨(h : ℤ), mem_offsets.mpr ⟨by omega, le_refl _⟩, ?_⟩
        simpa using (hp m).2
      rw [length_offsets] at hlt
      omega
    have hpart2 : ∑ m, ((offsets d).filter fun r => decide (r < p m)).length * w (y m) ≤
        2 * h * ∑ m, w (y m) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => Nat.mul_le_mul_right _ (hcount m)
    rcases Nat.eq_zero_or_pos d with hd | hd
    · -- with `d = 0` the match uses every block, so no block is skipped
      have hE0 : E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [hE, Finset.mem_filter] at hz
        have hcard : (Finset.univ.image y).card = Fintype.card (Fin b) := by
          rw [Finset.card_image_of_injective _ hinj]
          simp
          omega
        have := Finset.eq_univ_of_card _ hcard
        have hz' : z ∈ Finset.univ.image y := this ▸ Finset.mem_univ z
        obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hz'
        exact hz.2.1 m hm
      have hh0 : h = 0 := by omega
      rw [hE0, Finset.sum_empty] at htot ⊢
      rw [hh0] at hpart2
      simp only [hh0, Nat.mul_zero, Nat.zero_add, zero_mul] at hpart2 ⊢
      omega
    · have h1 : 2 * h + 1 ≤ 2 * d := by omega
      have h2 : 2 * h ≤ 2 * d := by omega
      calc (2 * h + 1) * ∑ z ∈ E, w z +
            ∑ m, ((offsets d).filter fun r => decide (r < p m)).length * w (y m)
          ≤ 2 * d * ∑ z ∈ E, w z + 2 * d * ∑ m, w (y m) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1)
              (hpart2.trans (Nat.mul_le_mul_right _ h2))
        _ = 2 * d * (∑ z ∈ E, w z + ∑ m, w (y m)) := by ring
        _ ≤ 2 * d * ℓ := Nat.mul_le_mul_left _ htot

/-! ### The block-chain lemma and SlideSort -/

/-- **Block-chain lemma for edit-distance neighbours.** (Shimizu and Tsuda 2011.)
Let `ℓ, d, b ∈ ℕ` and let `w : Fin b → ℕ` be the widths of `b` consecutive blocks of the
positions `0, …, ℓ - 1`, so `w 0 + ⋯ + w (b - 1) = ℓ`, block `i` starting at position
`q i = w 0 + ⋯ + w (i - 1)` (blocks and positions numbered from `0`, widths `0` allowed).
Strings are lists over a type with a Boolean equality test that agrees with equality, `D(s, t)`
is their unit-cost edit distance (`editDistance`), and `s`, `t` are neighbours when
`D(s, t) ≤ d`. Patterns and matching with offsets are `Pattern` and `Pattern.Matches`, and an
offset `r ∈ ℤ` is bounded when `-⌊d / 2⌋ ≤ r ≤ ⌊d / 2⌋`.

1. (The block-chain lemma.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, some pattern
   `X` of length `b - d` matches `s` with all offsets `0` and `t` with bounded offsets.
2. So, if `b > d`, for strings `S 0, …, S (n - 1)` of length `ℓ`, every pair `(i, j)` with
   `D(S i, S j) ≤ d` shares such a pattern, which matches `S i` with all offsets `0` and `S j`
   with bounded offsets.
3. (Pruning.) For lists `S 0, …, S (n - 1)`, if a pattern `X` of length `b - d` matches `S i`
   with all offsets `0` and `S j` with bounded offsets, where `i ≠ j`, then for every `k ≤ b - d`
   the pattern of the first `k` blocks of `X` and their words matches two lists `S i₁` and `S i₂`
   with `i₁ ≠ i₂`, each with bounded offsets, and some `S i₀` with all offsets `0`: pruning the
   patterns matched by fewer than two lists, or by none with all offsets `0`, loses no such
   pair.
4. (Banded verification.) For lists `s`, `t` with `|s| = ℓ`, the banded edit distance
   `bandedEditDistance s t d`, which fills the diagonal band of width `2 d + 1` of the
   edit-distance table, returns `min(D(s, t), d + 1)` with exactly `(ℓ + 1)(2 d + 1)` operations,
   so its value is at most `d` exactly when `D(s, t) ≤ d`; and `(ℓ + 1)(2 d + 1) ≤ 6 d ℓ` when
   `d ≥ 1` and `ℓ ≥ 1`.
5. (Canonical matches.) If `b > d` and `s`, `t` are neighbours of length `ℓ`, exactly one pair
   `(y, p)` with `y : Fin (b - d) → Fin b` and `p : Fin (b - d) → ℤ` is their canonical match
   (`IsCanonicalMatch`). If `b > d`, then for all lists `s`, `t` and every match `(y, p)` of them
   with `y : Fin (b - d) → Fin b` (a match as in `IsCanonicalMatch`), `canonicalCheck` returns
   `true` exactly when `(y, p)` is canonical, and charges at most `2 d ℓ` operations.
6. (Affine gap costs.) Let `A` be an alignment of lists `s`, `t` of length `ℓ`, and `γo, γe ∈ ℝ`.
   Let `g` and `g'` be the numbers of columns of `A` that pair a gap with a letter and a letter
   with a gap, `gₑ` its number of gap columns (`gapColumns`), `gₒ` its number of gap openings
   (`gapOpenings`) and `f` its number of columns pairing two different letters. Then `g = g'`,
   `gₑ = 2 g`, and `gₒ ≥ 2` when `g > 0`. If `γo ≥ 0` and the affine gap cost
   `affineCost γo γe A = f + gₒ γo + gₑ γe` is at most `d`, then
   `2 g γe ≤ d - 2 γo` when `g > 0`. If moreover `γe ≥ 1` and `b > d`, some pattern of length
   `b - d` matches `s` with all offsets `0` and `t` with offsets `p` such that
   `|p m| ≤ max(0, ⌊(d - 2 γo) / (2 γe)⌋)` for every `m`, and `p = 0` when `g = 0`.

Source: K. Shimizu and K. Tsuda, *SlideSort: all pairs similarity search for short reads*,
Bioinformatics 27(4) (2011), 464–470, Section 2 (Theorem 1), Sections 2.1–2.2 and Section 2.3
(Eq. (3)). -/
theorem block_chain_lemma [BEq α] [LawfulBEq α] {ℓ d b : ℕ} (w : Fin b → ℕ)
    (hw : ∑ j, w j = ℓ) :
    (d < b → ∀ s t : List α, s.length = ℓ → t.length = ℓ →
      (editDistance s t).ret.distance ≤ d →
      ∃ X : Pattern α w (b - d), X.Matches s 0 ∧ ∃ p : Fin (b - d) → ℤ,
        (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ)) ∧ X.Matches t p) ∧
    (d < b → ∀ {n : ℕ} (S : Fin n → List α), (∀ i, (S i).length = ℓ) →
      {ij : Fin n × Fin n | (editDistance (S ij.1) (S ij.2)).ret.distance ≤ d} ⊆
        {ij | ∃ X : Pattern α w (b - d), X.Matches (S ij.1) 0 ∧ ∃ p : Fin (b - d) → ℤ,
          (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ)) ∧ X.Matches (S ij.2) p}) ∧
    (∀ {n : ℕ} (S : Fin n → List α) (X : Pattern α w (b - d)) (i j : Fin n)
      (p : Fin (b - d) → ℤ), i ≠ j → X.Matches (S i) 0 →
      (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((d / 2 : ℕ) : ℤ)) → X.Matches (S j) p →
      ∀ k (hk : k ≤ b - d),
        (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ ∃ p₁ p₂ : Fin k → ℤ,
          (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p₁ m ∧ p₁ m ≤ ((d / 2 : ℕ) : ℤ)) ∧
          (∀ m, -((d / 2 : ℕ) : ℤ) ≤ p₂ m ∧ p₂ m ≤ ((d / 2 : ℕ) : ℤ)) ∧
          (X.take k hk).Matches (S i₁) p₁ ∧ (X.take k hk).Matches (S i₂) p₂) ∧
        ∃ i₀ : Fin n, (X.take k hk).Matches (S i₀) 0) ∧
    (∀ s t : List α, s.length = ℓ →
      bandedEditDistance s t d =
          ⟨min (editDistance s t).ret.distance (d + 1), (ℓ + 1) * (2 * d + 1)⟩ ∧
        ((bandedEditDistance s t d).ret ≤ d ↔ (editDistance s t).ret.distance ≤ d)) ∧
    (1 ≤ d → 1 ≤ ℓ → (ℓ + 1) * (2 * d + 1) ≤ 6 * d * ℓ) ∧
    (d < b → ∀ s t : List α, s.length = ℓ → t.length = ℓ →
      (editDistance s t).ret.distance ≤ d →
      ∃! yp : (Fin (b - d) → Fin b) × (Fin (b - d) → ℤ), IsCanonicalMatch w d s t yp.1 yp.2) ∧
    (d < b → ∀ (s t : List α) (y : Fin (b - d) → Fin b) (p : Fin (b - d) → ℤ),
      IsMatch w d s t y p →
      ((canonicalCheck w d s t y p).ret = true ↔ IsCanonicalMatch w d s t y p) ∧
        (canonicalCheck w d s t y p).time ≤ 2 * d * ℓ) ∧
    (∀ (s t : List α) (A : Alignment α) (γo γe : ℝ), s.length = ℓ → t.length = ℓ →
      IsAlignment A s t →
      gapsFirst A = gapsSecond A ∧ gapColumns A = 2 * gapsFirst A ∧
        (0 < gapsFirst A → 2 ≤ gapOpenings A) ∧
        (0 ≤ γo → affineCost γo γe A ≤ d → 0 < gapsFirst A →
          2 * (gapsFirst A : ℝ) * γe ≤ d - 2 * γo) ∧
        (0 ≤ γo → 1 ≤ γe → affineCost γo γe A ≤ d → d < b →
          ∃ X : Pattern α w (b - d), X.Matches s 0 ∧ ∃ p : Fin (b - d) → ℤ,
            (∀ m, |p m| ≤ max 0 ⌊(d - 2 * γo) / (2 * γe)⌋) ∧ X.Matches t p ∧
            (gapsFirst A = 0 → ∀ m, p m = 0))) := by
  refine ⟨fun hdb s t hs ht hst => exists_pattern_of_editDistance_le w hw hs ht hst hdb,
    fun hdb n S hS ij hij => exists_pattern_of_editDistance_le w hw (hS _) (hS _) hij hdb,
    fun S X i j p hij hXi hp hXj k hk => ⟨⟨i, j, hij, 0, _,
      fun _ => ⟨by simp only [Pi.zero_apply]; omega, by simp only [Pi.zero_apply]; omega⟩,
      fun _ => hp _, hXi.take k hk, hXj.take k hk⟩, i, hXi.take k hk⟩,
    fun s t hs => ?_, fun hd hℓ => by nlinarith,
    fun hdb s t hs ht hst => existsUnique_isCanonicalMatch w hw hs ht hst hdb,
    fun hdb s t y p hm => canonicalCheck_spec w hw (by omega) hm,
    fun s t A γo γe hs ht hA => blockChain_affine w hw hs ht hA γo γe⟩
  rw [bandedEditDistance_eq, hs]
  refine ⟨rfl, ?_⟩
  simp only
  omega

end Cslib.Bioinformatics.Filtering.BlockChain
