/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Indexing.BWT
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Fin

/-! # Search schemes and exact seeds for approximate pattern matching -/

@[expose] public section

namespace WantedExt.Biology.SearchSchemesWanted

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Indexing.BWT
open scoped BigOperators

/-- A permutation of the parts and cumulative lower and upper error bounds. -/
structure Search (p : ℕ) where
  order : Equiv.Perm (Fin p)
  lower : Fin p → ℕ
  upper : Fin p → ℕ

/-- Every visited prefix is an interval of parts; error bounds are ordered and monotone. -/
def Search.Valid {p : ℕ} (s : Search p) : Prop :=
  (∀ i : Fin p, ∃ a b : Fin p,
    (Finset.univ.filter (fun j => j ≤ i)).image s.order = Finset.Icc a b) ∧
  (∀ i, s.lower i ≤ s.upper i) ∧ Monotone s.lower ∧ Monotone s.upper

/-- Error counts are accumulated in search order, including the current part. -/
def Search.Accepts {p : ℕ} (s : Search p) (errors : Fin p → ℕ) : Prop :=
  ∀ i : Fin p,
    s.lower i ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), errors (s.order j) ∧
    (∑ j ∈ Finset.univ.filter (fun j => j ≤ i), errors (s.order j)) ≤ s.upper i

/-- A scheme covers every nonnegative partwise error distribution with total at most `k`. -/
def Covers {p : ℕ} (scheme : Set (Search p)) (k : ℕ) : Prop :=
  ∀ errors : Fin p → ℕ, (∑ j, errors j) ≤ k →
    ∃ s ∈ scheme, s.Accepts errors

/-- The seed is visited first, followed by its left neighbours, then its right neighbours. -/
def seedOrder {p : ℕ} (seed : Fin p) : Equiv.Perm (Fin p) :=
  let f : Fin p → Fin p := fun i =>
    ⟨if i.val ≤ seed.val then seed.val - i.val else i.val, by
      split_ifs <;> omega⟩
  { toFun := f
    invFun := f
    left_inv := by
      intro i
      apply Fin.ext
      dsimp [f]
      split_ifs <;> omega
    right_inv := by
      intro i
      apply Fin.ext
      dsimp [f]
      split_ifs <;> omega }

/-- Match one seed exactly, then extend on either side allowing at most `k` errors. -/
def seedSearch {p : ℕ} (k : ℕ) (seed : Fin p) : Search p :=
  ⟨seedOrder seed, fun _ => 0, fun i => if i.val = 0 then 0 else k⟩

/-- Exactly search every one of the `k + 1` parts. -/
def pigeonholeScheme (k : ℕ) : Set (Search (k + 1)) :=
  Set.range (seedSearch k)

/-- A distribution of at most `k` errors among `k + 1` parts has an error-free part. -/
theorem exists_zero_error (k : ℕ) (errors : Fin (k + 1) → ℕ)
    (herrors : (∑ j, errors j) ≤ k) : ∃ j, errors j = 0 := by
  by_contra h
  have hpositive : ∀ j, 1 ≤ errors j := by
    intro j
    have : errors j ≠ 0 := fun hj => h ⟨j, hj⟩
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpositive j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum
  omega

/-- The pigeonhole searches satisfy the connectivity and cumulative-bound requirements. -/
theorem seedSearch_valid {p : ℕ} (k : ℕ) (seed : Fin p) :
    (seedSearch k seed).Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val ≤ seed.val
    · refine ⟨⟨seed.val - i.val, by omega⟩, seed, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        dsimp [seedSearch, seedOrder]
        simp only [Fin.le_iff_val_le_val]
        split_ifs <;> omega
      · intro hx
        refine ⟨⟨seed.val - x.val, by omega⟩, ?_, ?_⟩
        · simp only [Fin.le_iff_val_le_val] at hx ⊢
          omega
        · apply Fin.ext
          dsimp [seedSearch, seedOrder]
          simp only [Fin.le_iff_val_le_val] at hx
          split_ifs <;> omega
    · refine ⟨⟨0, by omega⟩, i, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        dsimp [seedSearch, seedOrder]
        simp only [Fin.le_iff_val_le_val]
        split_ifs <;> omega
      · intro hx
        refine ⟨(seedOrder seed) x, ?_, (seedOrder seed).apply_symm_apply x⟩
        dsimp [seedOrder]
        simp only [Fin.le_iff_val_le_val] at hx ⊢
        split_ifs <;> omega
  · intro i
    exact Nat.zero_le _
  · intro i j hij
    exact le_rfl
  · intro i j hij
    dsimp [seedSearch]
    simp only [Fin.le_iff_val_le_val] at hij
    split_ifs <;> omega

/-- The pigeonhole strategy is a covering search scheme. -/
theorem pigeonholeScheme_covers (k : ℕ) : Covers (pigeonholeScheme k) k := by
  intro errors herrors
  obtain ⟨seed, hseed⟩ := exists_zero_error k errors herrors
  refine ⟨seedSearch k seed, ⟨seed, rfl⟩, ?_⟩
  intro i
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases hi : i.val = 0
  · have hfilter : Finset.univ.filter (fun j : Fin (k + 1) => j ≤ i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val]
      constructor
      · intro hj
        apply Fin.ext
        omega
      · rintro rfl
        exact le_rfl
    have horder : (seedOrder seed) i = seed := by
      apply Fin.ext
      dsimp [seedOrder]
      rw [ite_eq_left (by omega)]
      omega
    change (∑ j ∈ Finset.univ.filter (fun j => j ≤ i),
      errors ((seedOrder seed) j)) ≤ if i.val = 0 then 0 else k
    rw [ite_eq_left hi, hfilter, Finset.sum_singleton, horder, hseed]
  · have hsub : (∑ j ∈ Finset.univ.filter (fun j => j ≤ i),
        errors ((seedOrder seed) j)) ≤ ∑ j, errors ((seedOrder seed) j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
    have hperm : (∑ j, errors ((seedOrder seed) j)) = ∑ j, errors j :=
      Equiv.sum_comp (seedOrder seed) errors
    change (∑ j ∈ Finset.univ.filter (fun j => j ≤ i),
      errors ((seedOrder seed) j)) ≤ if i.val = 0 then 0 else k
    rw [ite_eq_right hi]
    exact hsub.trans (hperm ▸ herrors)

/-- Concatenate parts in pattern order, with disjoint consecutive positions. -/
def concatenate {α : Type*} {p : ℕ} (parts : Fin p → List α) : List α :=
  (List.ofFn parts).flatten

/-- Reuse Hamming distance on position functions or the edit-distance algorithm's result. -/
def distance {α : Type*} [DecidableEq α] [BEq α]
    (edit : Bool) (source target : List α) : ℕ :=
  if edit then (editDistance source target).ret.distance
  else hammingDist (fun i : Fin source.length => source[i.val]?)
    (fun i : Fin source.length => target[i.val]?)

/-- Hamming matching requires equal lengths; edit matching allows shifted boundaries. -/
def Within {α : Type*} [DecidableEq α] [BEq α]
    (edit : Bool) (source target : List α) (k : ℕ) : Prop :=
  (edit = false → source.length = target.length) ∧ distance edit source target ≤ k

/-- An exact seed position reported by the existing FM-index backward search. -/
def ExactHit {α : Type*} [LinearOrder α] (text seed : List α) (position : ℕ) : Prop :=
  ∃ row : ℕ, row < text.length + 1 ∧
    (sortedRotations text).getD row 0 = position ∧
    (backwardSearch (bwt text) seed).1 ≤ row ∧
    row < (backwardSearch (bwt text) seed).2

/-- Accept a full occurrence by extending aligned chunks in a connected search order.
For edit distance, chunks may be empty or have lengths different from the pattern parts. -/
def Found {α : Type*} [LinearOrder α] [BEq α] {p : ℕ}
    (edit : Bool) (text : List α) (parts : Fin p → List α)
    (scheme : Set (Search p)) (k start width : ℕ) : Prop :=
  ∃ chunks : Fin p → List α, ∃ errors : Fin p → ℕ,
    concatenate chunks = (text.drop start).take width ∧
    (∀ j, (edit = false → (parts j).length = (chunks j).length) ∧
      distance edit (parts j) (chunks j) = errors j) ∧
    (∑ j, errors j) ≤ k ∧ ∃ s ∈ scheme, s.Accepts errors ∧
      ∀ first : Fin p, first.val = 0 → s.upper first = 0 →
        parts (s.order first) = chunks (s.order first) ∧
        ExactHit text (parts (s.order first))
          (start + ∑ j ∈ Finset.univ.filter (fun j => j < s.order first),
            (chunks j).length)

/-- A covering connected search scheme finds every occurrence with at most `k` Hamming or
unit-cost Levenshtein errors. The partition has `p > 0` nonempty consecutive parts, and
occurrences are bounded substrings of the text. Aligned text chunks, rather than fixed offsets,
account for insertions and deletions. An initially exact search obtains its seed position from
FM-index backward search and approximately extends to the whole occurrence.

The pigeonhole scheme is the instance `p = k + 1`, `scheme = pigeonholeScheme k`:
`seedSearch_valid` and `pigeonholeScheme_covers` discharge its scheme hypotheses, and every
search has initial upper bound zero. Thus some part matches exactly and extending the exact
hits of all parts finds every allowed occurrence. A bidirectional FM index supports the
connected extension order; no runtime bound is asserted for the list-based index operations.

Source: L. Renders, K. Marchal and J. Fostier, "Dynamic partitioning of search patterns for
approximate pattern matching using search schemes", iScience 24(7) (2021), 102687,
Background on search schemes, https://doi.org/10.1016/j.isci.2021.102687. -/
public theorem_wanted searchScheme_lossless {α : Type*} [LinearOrder α] [BEq α]
    [LawfulBEq α] (edit : Bool) (p k : ℕ) (text : List α) (parts : Fin p → List α)
    (scheme : Set (Search p)) (hp : 0 < p) (hparts : ∀ j, parts j ≠ [])
    (hvalid : ∀ s ∈ scheme, s.Valid) (hcover : Covers scheme k)
    (start width : ℕ) (hbound : start + width ≤ text.length)
    (hoccurrence : Within edit (concatenate parts) ((text.drop start).take width) k) :
    Found edit text parts scheme k start width

end WantedExt.Biology.SearchSchemesWanted
