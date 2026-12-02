/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import CSLibExt.Bioinformatics.Filtering.CircularFragmentFilter
public import CSLibExt.Bioinformatics.Indexing.BWT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Search schemes and the pigeonhole principle

Approximate pattern matching looks for the occurrences of a pattern `P` in a text `T` with at most
`k` errors: a position `j` with `j + |P| ≤ |T|` at which `P` and the factor `T[j, j + |P|)` differ
in at most `k` positions (Hamming distance, `HammingLE`), or a factor `T[a, b) = T.extract a b`
at edit distance at most `k` from `P` (`editDistance`). The pattern is split into consecutive,
possibly empty, parts: for `parts : Fin p → List α`, `pattern parts` is `P = P₀ P₁ ⋯ P_{p-1}`, and
part `Pᵢ` starts at position `partStart parts i = |P₀ ⋯ P_{i-1}|` of `P`.

The *pigeonhole principle*: when `P` is split into `k + 1` parts, every occurrence with at most
`k` errors matches some part exactly, at the position where that part lies in the occurrence. So
all occurrences are found by matching each part exactly with FM-index backward search
(`backwardSearch`) and extending each exact hit approximately to the whole pattern, which for edit
distance means cutting the occurrence into one piece per part with at most `k` errors in all.

*Search schemes* refine this strategy for a bidirectional index. A search `(π, L, U)` over `p`
parts (`Search`) matches the parts in the order `π 0, π 1, …, π (p - 1)`, the parts matched so far
always forming a contiguous block of the pattern (the connectivity property), and bounds the
cumulative number of errors after step `t` below by `L t` and above by `U t`, where `L ≤ U` and
both are non-decreasing. It accepts a distribution `e` of errors over the parts (`Search.Accepts`)
when `L t ≤ e (π 0) + ⋯ + e (π t) ≤ U t` for every step `t`, and a set of searches is a search
scheme for `k` errors (`IsSearchScheme`) when every distribution of at most `k` errors over the
parts is accepted by one of its searches.

## Main results

* `pigeonhole_principle`: the pigeonhole principle and the filter it gives, for Hamming and for
  edit distance, with the exact matching done by backward search on the Burrows–Wheeler transform
  of `T`; for edit distance the filter finds exactly the occurrences.
* `IsSearchScheme.lossless`: a search scheme for `k` errors is lossless. For each occurrence with
  at most `k` errors, some search of the scheme accepts the distribution of its errors over the
  parts: the mismatches of each part for Hamming distance, and for edit distance (with `p ≥ 1`
  parts) the distances between the parts and the pieces of a cut of the occurrence.
* `isSearchScheme_exampleScheme`: the searches `(123, 000, 022)`, `(321, 000, 012)` and
  `(213, 001, 012)` form a search scheme for `2` errors over `3` parts.
* `isSearchScheme_range_pigeonholeSearch`: the pigeonhole strategy is the search scheme of the
  `k + 1` searches over `k + 1` parts that each start with one part matched exactly.
* `exists_row_iff_matchAt`: backward search for a word returns a row interval holding a row whose
  rotation starts at position `q` exactly when the word occurs in the text at `q`.

## Implementation notes

Parts, steps and positions are numbered from `0`: the source's `S₁ = (123, 000, 022)` is
`exampleSearch₁`, with `order = Equiv.refl _`, `lower = ![0, 0, 0]` and `upper = ![0, 2, 2]`.
`hammingErrors` counts the mismatches of a part laid on the text; on a factor of the text it is
the Hamming distance (`hammingLE_take_drop_iff`). For edit distance the pieces of an occurrence
come from cutting an optimal edit script along the parts (`exists_pieces_of_editDistance`).

The source matches the parts with a bidirectional FM index, which extends a match by one letter on
either side in constant time. That index is not modelled: the exact match of a part is the
backward search of `CSLibExt.Bioinformatics.Indexing.BWT`, the approximate extensions and the
distributions of errors are stated on the text itself, and no running time is claimed.

## References

* L. Renders, K. Marchal, J. Fostier, *Dynamic partitioning of search patterns for approximate
  pattern matching using search schemes*, iScience 24(7) (2021) 102687: the introduction (the
  pigeonhole principle, search schemes after Kucherov, Salikhov and Tsur, and the example) and the
  STAR methods (the bidirectional FM index).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Indexing.SearchSchemes

open Finset
open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.BWT Cslib.Bioinformatics.Filtering.CircularFragmentFilter

variable {α : Type*}

/-! ### Patterns split into parts -/

-- The pattern `P = P₀ P₁ ⋯ P_{p-1}` with the parts `P₀, …, P_{p-1}`.
def pattern {p : ℕ} (parts : Fin p → List α) : List α :=
  (List.ofFn parts).flatten

-- The position `|P₀ ⋯ P_{i-1}|` at which part `i` starts in the pattern.
def partStart {p : ℕ} (parts : Fin p → List α) (i : Fin p) : ℕ :=
  ((List.ofFn parts).take i).flatten.length

theorem pattern_succ {p : ℕ} (parts : Fin (p + 1) → List α) :
    pattern parts = parts 0 ++ pattern (Fin.tail parts) := by
  simp only [pattern, List.ofFn_succ, List.flatten_cons]
  rfl

theorem partStart_zero {p : ℕ} (parts : Fin (p + 1) → List α) : partStart parts 0 = 0 := by
  simp [partStart]

theorem partStart_succ {p : ℕ} (parts : Fin (p + 1) → List α) (i : Fin p) :
    partStart parts i.succ = (parts 0).length + partStart (Fin.tail parts) i := by
  simp only [partStart, List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.flatten_cons,
    List.length_append]
  rfl

-- The pattern is the parts before part `i`, then part `i`, then the parts after it.
theorem pattern_eq_append {p : ℕ} (parts : Fin p → List α) (i : Fin p) :
    pattern parts = ((List.ofFn parts).take i).flatten ++ parts i ++
      ((List.ofFn parts).drop (i + 1)).flatten := by
  have hi : (i : ℕ) < (List.ofFn parts).length := by simp
  conv_lhs => rw [pattern, ← List.take_append_drop i (List.ofFn parts),
    List.drop_eq_getElem_cons hi]
  simp [List.flatten_append, List.getElem_ofFn]

theorem partStart_add_length_le {p : ℕ} (parts : Fin p → List α) (i : Fin p) :
    partStart parts i + (parts i).length ≤ (pattern parts).length := by
  rw [pattern_eq_append parts i, partStart]
  simp only [List.length_append]
  omega

-- Pieces that make up `T[a, b)` lie in `T` where they lie in `T[a, b)`.
theorem matchAt_of_pattern_eq_extract {p : ℕ} (pieces : Fin p → List α) {T : List α}
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.length) (h : pattern pieces = T.extract a b) (i : Fin p) :
    MatchAt (pieces i) T (a + partStart pieces i) := by
  have hlen := partStart_add_length_le pieces i
  rw [h, List.extract_eq_take_drop, List.length_take, List.length_drop] at hlen
  refine ⟨by omega, ?_⟩
  have hT : T.drop a = pattern pieces ++ (T.drop a).drop (b - a) := by
    rw [h, List.extract_eq_take_drop, List.take_append_drop]
  rw [← List.drop_drop, hT, pattern_eq_append pieces i, partStart, List.append_assoc,
    List.append_assoc, List.drop_left]
  exact List.prefix_append _ _

/-! ### Mismatches -/

-- The number of positions `t < |u|` at which `u`, laid on the text `T` from position `q`,
-- differs from `T`; a position past the end of `T` counts as a mismatch.
def hammingErrors [DecidableEq α] (u T : List α) (q : ℕ) : ℕ :=
  #{t ∈ range u.length | u[t]? ≠ T[q + t]?}

theorem hammingErrors_append [DecidableEq α] (u v T : List α) (q : ℕ) :
    hammingErrors (u ++ v) T q = hammingErrors u T q + hammingErrors v T (q + u.length) := by
  simp only [hammingErrors, card_filter, List.length_append, sum_range_add]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    rw [List.getElem?_append_left (mem_range.1 ht)]
  · refine sum_congr rfl fun t _ => ?_
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Nat.add_assoc]

-- The mismatches of the pattern are those of its parts, each laid on the text where it lies in
-- the pattern.
theorem hammingErrors_pattern [DecidableEq α] :
    ∀ {p : ℕ} (parts : Fin p → List α) (T : List α) (q : ℕ),
      hammingErrors (pattern parts) T q = ∑ i, hammingErrors (parts i) T (q + partStart parts i)
  | 0, parts, T, q => by simp [hammingErrors, pattern]
  | p + 1, parts, T, q => by
    rw [pattern_succ, hammingErrors_append, Fin.sum_univ_succ,
      hammingErrors_pattern (Fin.tail parts) T (q + (parts 0).length)]
    simp only [partStart_zero, Nat.add_zero, partStart_succ, Nat.add_assoc]
    rfl

-- On a factor of the text, `HammingLE` bounds the number of mismatches.
theorem hammingLE_take_drop_iff [DecidableEq α] {k q : ℕ} {u T : List α}
    (hq : q + u.length ≤ T.length) :
    HammingLE k ((T.drop q).take u.length) u ↔ hammingErrors u T q ≤ k := by
  have hlen : ((T.drop q).take u.length).length = u.length := by simp; omega
  have hd : hammingDist ((T.drop q).take u.length).get (u.get ∘ Fin.cast hlen) =
      hammingErrors u T q := by
    rw [hammingDist, card_filter, hammingErrors, card_filter]
    have key : ∀ i : Fin ((T.drop q).take u.length).length,
        (if ((T.drop q).take u.length).get i ≠ (u.get ∘ Fin.cast hlen) i then 1 else 0) =
          (fun t : ℕ => if u[t]? ≠ T[q + t]? then 1 else 0) i := by
      intro i
      have hi : (i : ℕ) < u.length := i.2.trans_eq hlen
      have h₁ : ((T.drop q).take u.length)[(i : ℕ)]? = T[q + i]? := by
        rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      have h₂ := List.getElem?_eq_getElem i.2
      have h₃ := List.getElem?_eq_getElem hi
      have hiff : ((T.drop q).take u.length).get i ≠ (u.get ∘ Fin.cast hlen) i ↔
          u[(i : ℕ)]? ≠ T[q + i]? := by
        rw [← h₁, h₂, h₃, ne_eq, ne_eq, Option.some.injEq, eq_comm]
        rfl
      simp only [hiff]
    rw [sum_congr rfl fun i _ => key i]
    exact (Fin.sum_univ_eq_sum_range (fun t => if u[t]? ≠ T[q + t]? then 1 else 0) _).trans
      (by rw [hlen])
  exact ⟨fun ⟨_, hk⟩ => hd.symm.trans_le hk, fun hk => ⟨hlen, hd.trans_le hk⟩⟩

-- Errors totalling at most `k` over `k + 1` parts leave some part without errors.
private theorem exists_eq_zero_of_sum_le {k : ℕ} {e : Fin (k + 1) → ℕ} (h : ∑ i, e i ≤ k) :
    ∃ i, e i = 0 := by
  obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := e) (g := fun _ => 1)
    (by simpa using Nat.lt_succ_of_le h)
  exact ⟨i, Nat.lt_one_iff.1 hi⟩

-- If the pattern `P₀ ⋯ P_k` occurs in `T` at `j` with at most `k` mismatches, some part occurs
-- in `T` exactly where it lies in that occurrence.
theorem exists_matchAt_of_hammingLE_take_drop [DecidableEq α] {k : ℕ}
    (parts : Fin (k + 1) → List α) {T : List α} {j : ℕ}
    (hj : j + (pattern parts).length ≤ T.length)
    (h : HammingLE k ((T.drop j).take (pattern parts).length) (pattern parts)) :
    ∃ i, MatchAt (parts i) T (j + partStart parts i) := by
  obtain ⟨i, hi, -, hpre⟩ := exists_matchAt_of_hammingLE (ys := List.ofFn parts) (by simp) h
  rw [List.length_ofFn] at hi
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · have := partStart_add_length_le parts ⟨i, hi⟩
    simp only [partStart] at this ⊢
    omega
  · rw [List.getElem_ofFn] at hpre
    refine hpre.trans ?_
    rw [List.drop_take, ← List.drop_drop, partStart]
    exact List.take_prefix _ _

/-! ### Edit scripts -/

private theorem cost_append (σ τ : EditScript α) :
    EditScript.cost (σ ++ τ) = σ.cost + τ.cost := by
  induction σ with
  | nil => simp [EditScript.cost]
  | cons s σ ih => simp [EditScript.cost, ih, Nat.add_assoc]

private theorem cost_flatten_ofFn {p : ℕ} (σs : Fin p → EditScript α) :
    EditScript.cost (List.ofFn σs).flatten = ∑ i, (σs i).cost := by
  induction p with
  | zero => simp [EditScript.cost]
  | succ p ih =>
    rw [List.ofFn_succ, List.flatten_cons, cost_append, ih, Fin.sum_univ_succ]

-- Scripts run one after the other on consecutive inputs.
private theorem apply?_append [BEq α] {σ τ : EditScript α} {x y u v : List α}
    (hσ : σ.apply? x = some u) (hτ : τ.apply? y = some v) :
    (σ ++ τ).apply? (x ++ y) = some (u ++ v) := by
  induction σ generalizing x u with
  | nil =>
    cases x with
    | nil =>
      simp only [EditScript.apply?, Option.some.injEq] at hσ
      subst hσ
      simpa using hτ
    | cons c x => simp [EditScript.apply?] at hσ
  | cons s σ ih =>
    cases s with
    | keep a =>
      cases x with
      | nil => simp [EditScript.apply?] at hσ
      | cons c x =>
        simp only [EditScript.apply?] at hσ
        split_ifs at hσ with hac
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hσ
        simp [EditScript.apply?, hac, ih hw]
    | delete a =>
      cases x with
      | nil => simp [EditScript.apply?] at hσ
      | cons c x =>
        simp only [EditScript.apply?] at hσ
        split_ifs at hσ with hac
        simp [EditScript.apply?, hac, ih hσ]
    | insert a =>
      simp only [EditScript.apply?] at hσ
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hσ
      simp [EditScript.apply?, ih hw]
    | substitute a b =>
      cases x with
      | nil => simp [EditScript.apply?] at hσ
      | cons c x =>
        simp only [EditScript.apply?] at hσ
        split_ifs at hσ with hac
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hσ
        simp [EditScript.apply?, hac, ih hw]

-- A script run on consecutive inputs splits into scripts run on each of them.
private theorem exists_split [BEq α] {σ : EditScript α} {x y w : List α}
    (h : σ.apply? (x ++ y) = some w) :
    ∃ σ₁ σ₂ u v, σ = σ₁ ++ σ₂ ∧ w = u ++ v ∧ σ₁.apply? x = some u ∧ σ₂.apply? y = some v := by
  induction σ generalizing x w with
  | nil =>
    cases x with
    | nil => exact ⟨[], [], [], w, rfl, rfl, rfl, h⟩
    | cons c x => simp [EditScript.apply?] at h
  | cons s σ ih =>
    cases x with
    | nil => exact ⟨[], s :: σ, [], w, rfl, rfl, rfl, h⟩
    | cons c x =>
      cases s with
      | keep a =>
        simp only [List.cons_append, EditScript.apply?] at h
        split_ifs at h with hac
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨σ₁, σ₂, u, v, rfl, rfl, h₁, h₂⟩ := ih hw'
        exact ⟨.keep a :: σ₁, σ₂, a :: u, v, rfl, rfl, by simp [EditScript.apply?, hac, h₁], h₂⟩
      | delete a =>
        simp only [List.cons_append, EditScript.apply?] at h
        split_ifs at h with hac
        obtain ⟨σ₁, σ₂, u, v, rfl, rfl, h₁, h₂⟩ := ih h
        exact ⟨.delete a :: σ₁, σ₂, u, v, rfl, rfl, by simp [EditScript.apply?, hac, h₁], h₂⟩
      | insert a =>
        simp only [List.cons_append, EditScript.apply?] at h
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨σ₁, σ₂, u, v, rfl, rfl, h₁, h₂⟩ := ih (x := c :: x) hw'
        exact ⟨.insert a :: σ₁, σ₂, a :: u, v, rfl, rfl, by simp [EditScript.apply?, h₁], h₂⟩
      | substitute a b =>
        simp only [List.cons_append, EditScript.apply?] at h
        split_ifs at h with hac
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨σ₁, σ₂, u, v, rfl, rfl, h₁, h₂⟩ := ih hw'
        exact ⟨.substitute a b :: σ₁, σ₂, b :: u, v, rfl, rfl,
          by simp [EditScript.apply?, hac, h₁], h₂⟩

-- A script that turns the pattern into `w` splits into scripts that turn each part into a piece
-- of `w`, the pieces making up `w` in order.
private theorem exists_pieces [BEq α] :
    ∀ {p : ℕ} (parts : Fin (p + 1) → List α) {σ : EditScript α} {w : List α},
      σ.apply? (pattern parts) = some w →
      ∃ (pieces : Fin (p + 1) → List α) (σs : Fin (p + 1) → EditScript α),
        pattern pieces = w ∧ (List.ofFn σs).flatten = σ ∧
        ∀ i, (σs i).apply? (parts i) = some (pieces i)
  | 0, parts, σ, w, h => by
    refine ⟨fun _ => w, fun _ => σ, by simp [pattern], by simp, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simpa [pattern] using h
  | p + 1, parts, σ, w, h => by
    rw [pattern_succ] at h
    obtain ⟨σ₁, σ₂, u, v, rfl, rfl, h₁, h₂⟩ := exists_split h
    obtain ⟨pieces, σs, rfl, rfl, hσs⟩ := exists_pieces (Fin.tail parts) h₂
    refine ⟨Fin.cons u pieces, Fin.cons σ₁ σs, ?_, ?_, ?_⟩
    · rw [pattern_succ]
      rfl
    · simp [List.ofFn_succ]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using h₁
      | succ i =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hσs i

-- Edit distance is subadditive under concatenation.
theorem editDistance_append_le [BEq α] [LawfulBEq α] (x₁ x₂ y₁ y₂ : List α) :
    (editDistance (x₁ ++ x₂) (y₁ ++ y₂)).ret.distance ≤
      (editDistance x₁ y₁).ret.distance + (editDistance x₂ y₂).ret.distance := by
  have h := apply?_append (editDistance_script_applies x₁ y₁) (editDistance_script_applies x₂ y₂)
  calc _ ≤ ((editDistance x₁ y₁).ret.script ++ (editDistance x₂ y₂).ret.script).cost :=
        editDistance_minimal _ _ _ h
    _ = _ := by rw [cost_append, editDistance_script_cost, editDistance_script_cost]

-- The edit distance between two patterns is at most the sum of the distances of their parts.
theorem editDistance_pattern_le [BEq α] [LawfulBEq α] :
    ∀ {p : ℕ} (parts pieces : Fin p → List α),
      (editDistance (pattern parts) (pattern pieces)).ret.distance ≤
        ∑ i, (editDistance (parts i) (pieces i)).ret.distance
  | 0, parts, pieces => by simp [pattern, editDistance_nil_left]
  | p + 1, parts, pieces => by
    rw [pattern_succ, pattern_succ, Fin.sum_univ_succ]
    exact (editDistance_append_le _ _ _ _).trans
      (Nat.add_le_add_left (editDistance_pattern_le (Fin.tail parts) (Fin.tail pieces)) _)

-- An optimal alignment of the pattern with `w` cuts `w` into pieces, one per part, with at most
-- as many errors in all.
theorem exists_pieces_of_editDistance [BEq α] [LawfulBEq α] {p : ℕ}
    (parts : Fin (p + 1) → List α) (w : List α) :
    ∃ pieces : Fin (p + 1) → List α, pattern pieces = w ∧
      ∑ i, (editDistance (parts i) (pieces i)).ret.distance ≤
        (editDistance (pattern parts) w).ret.distance := by
  obtain ⟨pieces, σs, hw, hσ, hσs⟩ :=
    exists_pieces parts (editDistance_script_applies (pattern parts) w)
  refine ⟨pieces, hw, ?_⟩
  calc ∑ i, (editDistance (parts i) (pieces i)).ret.distance
      ≤ ∑ i, (σs i).cost := sum_le_sum fun i _ => editDistance_minimal _ _ _ (hσs i)
    _ = EditScript.cost (List.ofFn σs).flatten := (cost_flatten_ofFn σs).symm
    _ = _ := by rw [hσ, editDistance_script_cost]

-- If the pattern `P₀ ⋯ P_k` is at edit distance at most `k` from `T[a, b)`, some part occurs in
-- `T` exactly, as a piece of a cut of `T[a, b)` with at most `k` errors in all.
theorem exists_exact_part_of_editDistance_le [BEq α] [LawfulBEq α] {k : ℕ}
    (parts : Fin (k + 1) → List α) {T : List α} {a b : ℕ} (hab : a ≤ b) (hb : b ≤ T.length)
    (h : (editDistance (pattern parts) (T.extract a b)).ret.distance ≤ k) :
    ∃ i, ∃ pieces : Fin (k + 1) → List α, pattern pieces = T.extract a b ∧ pieces i = parts i ∧
      ∑ l, (editDistance (parts l) (pieces l)).ret.distance ≤ k ∧
      MatchAt (parts i) T (a + partStart pieces i) := by
  obtain ⟨pieces, hw, hsum⟩ := exists_pieces_of_editDistance parts (T.extract a b)
  obtain ⟨i, hi⟩ := exists_eq_zero_of_sum_le (hsum.trans h)
  have hpi : pieces i = parts i := ((editDistance_eq_zero_iff _ _).1 hi).symm
  refine ⟨i, pieces, hw, hpi, hsum.trans h, ?_⟩
  rw [← hpi]
  exact matchAt_of_pattern_eq_extract pieces hab hb hw i

/-! ### Exact matching with backward search -/

private theorem length_sortedRotations' [LinearOrder α] (t : List α) :
    (sortedRotations t).length = t.length + 1 := by
  simp [sortedRotations, List.length_mergeSort]

private theorem mem_sortedRotations [LinearOrder α] {t : List α} {i : ℕ} :
    i ∈ sortedRotations t ↔ i ≤ t.length := by
  rw [sortedRotations, (List.mergeSort_perm _ _).mem_iff, List.mem_range, Nat.lt_succ_iff]

-- A word is a prefix of the rotation of `t ⊥` from position `q ≤ |t|` exactly when it occurs in
-- `t` at `q`.
private theorem map_coe_prefix_rotate_iff (t P : List α) {q : ℕ} (hq : q ≤ t.length) :
    P.map (↑) <+: (withSentinel t).rotate q ↔ P <+: t.drop q := by
  rw [List.rotate_eq_drop_append_take (by simp [withSentinel]; omega), withSentinel,
    List.drop_append_of_le_length (by simpa using hq), ← List.map_drop, List.append_assoc,
    List.singleton_append]
  exact map_coe_prefix_append_bot_cons_iff P (t.drop q) _

-- Backward search for `P` on the transform of `T` returns an interval of rows one of which holds
-- the rotation from position `q` of `T`, exactly when `P` occurs in `T` at `q`.
theorem exists_row_iff_matchAt [LinearOrder α] (T P : List α) (q : ℕ) :
    (∃ r, (backwardSearch (bwt T) P).1 ≤ r ∧ r < (backwardSearch (bwt T) P).2 ∧
      (sortedRotations T).getD r 0 = q) ↔ MatchAt P T q := by
  constructor
  · rintro ⟨r, h₁, h₂, rfl⟩
    have hr : r < T.length + 1 := by
      have := (backwardSearch_bounds (bwt T) P).2
      rw [length_bwt] at this
      omega
    have hr' : r < (sortedRotations T).length := by rwa [length_sortedRotations']
    have hq : (sortedRotations T).getD r 0 ≤ T.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
      exact mem_sortedRotations.1 (List.getElem_mem hr')
    exact ⟨hq, (map_coe_prefix_rotate_iff T P hq).1 ((backwardSearch_spec T P r hr).1 ⟨h₁, h₂⟩)⟩
  · rintro ⟨hq, hP⟩
    obtain ⟨r, hr', hrq⟩ := List.getElem_of_mem (mem_sortedRotations.2 hq)
    have hr : r < T.length + 1 := by rwa [length_sortedRotations'] at hr'
    have hd : (sortedRotations T).getD r 0 = q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some, hrq]
    have hspec := (backwardSearch_spec T P r hr).2
    rw [hd] at hspec
    obtain ⟨h₁, h₂⟩ := hspec ((map_coe_prefix_rotate_iff T P hq).2 hP)
    exact ⟨r, h₁, h₂, hd⟩

/-! ### The pigeonhole principle -/

/-- **Pigeonhole principle for approximate pattern matching.** Let $T$ be a text over a linearly
ordered alphabet, $k$ a natural number and $P = P_0 P_1 \cdots P_k$ a pattern split into $k + 1$
consecutive, possibly empty, parts, part $P_i$ starting at position $s_i = |P_0 \cdots P_{i-1}|$
of $P$. Write $\mathrm{BS}(P_i)$ for the row interval $[sp, ep)$ that FM-index backward search for
$P_i$ returns on the Burrows–Wheeler transform of $T$, and $\mathrm{SA}[r]$ for the position of
$T$ at which the rotation of $T\bot$ in row $r$ of the sorted rotation matrix starts.

* Hamming distance: if $j + |P| \le |T|$ and $P$ differs from the factor $T[j, j + |P|)$ in at
  most $k$ positions, then some part $P_i$ occurs exactly in $T$ at the position $j + s_i$ where
  it lies in that occurrence, and $\mathrm{BS}(P_i)$ holds a row $r$ with
  $\mathrm{SA}[r] = j + s_i$.
* Edit distance: if $a \le b \le |T|$, the factor $T[a, b)$ is at edit distance at most $k$ from
  $P$ if and only if there are an index $i$ and pieces $W_0, \dots, W_k$ such that
  $T[a, b) = W_0 W_1 \cdots W_k$, $W_i = P_i$, $\sum_l d(P_l, W_l) \le k$ for the edit distance
  $d$, the part $P_i$ occurs exactly in $T$ at the position $q = a + |W_0 \cdots W_{i-1}|$, and
  $\mathrm{BS}(P_i)$ holds a row $r$ with $\mathrm{SA}[r] = q$.

Hence every occurrence with at most $k$ errors is found by matching each part exactly with
backward search and extending each exact hit approximately to the whole pattern, for edit
distance with one piece of text for each other part and at most $k$ errors in all; and for edit
distance every such extension is an occurrence. An empty part occurs at every position
$q \le |T|$.

Source: L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for
approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction. -/
theorem pigeonhole_principle [LinearOrder α] (k : ℕ) (parts : Fin (k + 1) → List α)
    (T : List α) :
    (∀ j, j + (pattern parts).length ≤ T.length →
      HammingLE k ((T.drop j).take (pattern parts).length) (pattern parts) →
      ∃ i, MatchAt (parts i) T (j + partStart parts i) ∧
        ∃ r, (backwardSearch (bwt T) (parts i)).1 ≤ r ∧
          r < (backwardSearch (bwt T) (parts i)).2 ∧
          (sortedRotations T).getD r 0 = j + partStart parts i) ∧
    ∀ a b, a ≤ b → b ≤ T.length →
      ((editDistance (pattern parts) (T.extract a b)).ret.distance ≤ k ↔
        ∃ i, ∃ pieces : Fin (k + 1) → List α, pattern pieces = T.extract a b ∧
          pieces i = parts i ∧ ∑ l, (editDistance (parts l) (pieces l)).ret.distance ≤ k ∧
          MatchAt (parts i) T (a + partStart pieces i) ∧
          ∃ r, (backwardSearch (bwt T) (parts i)).1 ≤ r ∧
            r < (backwardSearch (bwt T) (parts i)).2 ∧
            (sortedRotations T).getD r 0 = a + partStart pieces i) := by
  refine ⟨fun j hj h => ?_, fun a b hab hb => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := exists_matchAt_of_hammingLE_take_drop parts hj h
    exact ⟨i, hi, (exists_row_iff_matchAt T (parts i) _).2 hi⟩
  · obtain ⟨i, pieces, hw, hi, hsum, hmatch⟩ :=
      exists_exact_part_of_editDistance_le parts hab hb h
    exact ⟨i, pieces, hw, hi, hsum, hmatch, (exists_row_iff_matchAt T (parts i) _).2 hmatch⟩
  · rintro ⟨i, pieces, hw, -, hsum, -, -⟩
    rw [← hw]
    exact (editDistance_pattern_le parts pieces).trans hsum

/-! ### Searches and search schemes -/

-- A search `(π, L, U)` over `p` parts, numbered from `0`: the parts are matched in the order
-- `π 0, π 1, …, π (p - 1)`, and after step `t` the cumulative number of errors must lie between
-- `L t` and `U t`.
structure Search (p : ℕ) where
  /-- The order in which the parts are matched: step `t` matches part `order t`. -/
  order : Equiv.Perm (Fin p)
  /-- The lower bounds `L` on the cumulative number of errors after each step. -/
  lower : Fin p → ℕ
  /-- The upper bounds `U` on the cumulative number of errors after each step. -/
  upper : Fin p → ℕ
  /-- The connectivity property: the parts matched in steps `0, …, t` form a contiguous block. -/
  ordConnected_image_Iic (t : Fin p) : (order '' Set.Iic t).OrdConnected
  /-- Each lower bound is at most the upper bound of the same step. -/
  lower_le_upper (t : Fin p) : lower t ≤ upper t
  /-- The lower bounds do not decrease. -/
  monotone_lower : Monotone lower
  /-- The upper bounds do not decrease. -/
  monotone_upper : Monotone upper

namespace Search

variable {p : ℕ}

-- The cumulative number of errors after steps `0, …, t` of `S`, when part `i` has `e i` errors.
def cumulative (S : Search p) (e : Fin p → ℕ) (t : Fin p) : ℕ :=
  ∑ s ∈ Iic t, e (S.order s)

-- `S` accepts the distribution `e` of errors over the parts: after each step `t` the cumulative
-- number of errors lies between `L t` and `U t`.
def Accepts (S : Search p) (e : Fin p → ℕ) : Prop :=
  ∀ t, S.lower t ≤ S.cumulative e t ∧ S.cumulative e t ≤ S.upper t

instance (S : Search p) (e : Fin p → ℕ) : Decidable (S.Accepts e) :=
  inferInstanceAs (Decidable (∀ _, _))

end Search

/-- **Search schemes for approximate pattern matching.** Let $p$ and $k$ be natural numbers and
number the $p$ parts of a pattern $0, \dots, p - 1$. A *search* $(\pi, L, U)$ over the $p$ parts
consists of a permutation $\pi$ of the parts, the order in which they are matched, and two arrays
$L$ and $U$ of $p$ natural numbers, such that for every step $t$ the parts
$\pi(0), \dots, \pi(t)$ form a contiguous block of part indices (the connectivity property),
$L(t) \le U(t)$, and $L$ and $U$ are non-decreasing; $L(t)$ and $U(t)$ are lower and upper bounds
on the cumulative number of errors once the parts $\pi(0), \dots, \pi(t)$ have been matched. The
search *accepts* a distribution of errors over the parts, with $e_i$ errors in part $i$, when
$L(t) \le e_{\pi(0)} + \cdots + e_{\pi(t)} \le U(t)$ for every step $t$. A set of searches over
the $p$ parts is a *search scheme for $k$ errors* when every distribution with
$e_0 + \cdots + e_{p-1} \le k$ is accepted by at least one of its searches.

Source: L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for
approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction. -/
def IsSearchScheme {p : ℕ} (k : ℕ) (scheme : Set (Search p)) : Prop :=
  ∀ e : Fin p → ℕ, ∑ i, e i ≤ k → ∃ S ∈ scheme, S.Accepts e

-- The connectivity property, in a form that can be decided.
theorem ordConnected_image_Iic_iff {p : ℕ} (π : Equiv.Perm (Fin p)) (t : Fin p) :
    (π '' Set.Iic t).OrdConnected ↔
      ∀ a b m, a ≤ t → b ≤ t → π a ≤ m → m ≤ π b → ∃ c, c ≤ t ∧ π c = m := by
  constructor
  · intro h a b m ha hb h₁ h₂
    obtain ⟨c, hc, rfl⟩ := h.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨h₁, h₂⟩
    exact ⟨c, hc, rfl⟩
  · intro h
    refine ⟨?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ m ⟨h₁, h₂⟩
    obtain ⟨c, hc, rfl⟩ := h a b m ha hb h₁ h₂
    exact ⟨c, hc, rfl⟩

-- Losslessness need only be checked on distributions with at most `k` errors in each part.
theorem isSearchScheme_iff_forall_fin {p k : ℕ} {scheme : Set (Search p)} :
    IsSearchScheme k scheme ↔
      ∀ e : Fin p → Fin (k + 1), ∑ i, (e i : ℕ) ≤ k → ∃ S ∈ scheme, S.Accepts fun i => e i := by
  refine ⟨fun h e he => h _ he, fun h e he => ?_⟩
  have hle : ∀ i, e i < k + 1 := fun i =>
    Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he)
  simpa using h (fun i => ⟨e i, hle i⟩) he

/-- **Search schemes are lossless.** Let $k$ and $p$ be natural numbers and $\mathcal{S}$ a search
scheme for $k$ errors over $p$ parts. Let $T$ be a text over an alphabet with decidable equality
and $P = P_0 P_1 \cdots P_{p-1}$ a pattern split into $p$ consecutive, possibly empty, parts, part
$P_i$ starting at position $s_i = |P_0 \cdots P_{i-1}|$ of $P$.

* Hamming distance: for every position $j$ with $j + |P| \le |T|$ at which $P$ differs from the
  factor $T[j, j + |P|)$ in at most $k$ positions, some search of $\mathcal{S}$ accepts the
  distribution $e$ in which $e_i$ is the number of positions at which $P_i$ differs from the
  factor $T[j + s_i, j + s_i + |P_i|)$ under it.
* Edit distance: if $p \ge 1$, then for all natural numbers $a$ and $b$ such that the factor
  $T[a, b)$, the letters of $T$ at the positions $a \le t < b$, is at edit distance at most $k$
  from $P$, there are pieces $W_0, \dots, W_{p-1}$ with $T[a, b) = W_0 W_1 \cdots W_{p-1}$ such
  that some search of $\mathcal{S}$ accepts the distribution $e_i = d(P_i, W_i)$, $d$ the edit
  distance.

So every occurrence with at most $k$ errors is reached by some search of the scheme, which
matches the parts in its order within its bounds on the cumulative number of errors.

Source: L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for
approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction. -/
theorem IsSearchScheme.lossless [DecidableEq α] {k p : ℕ} {scheme : Set (Search p)}
    (hS : IsSearchScheme k scheme) (parts : Fin p → List α) (T : List α) :
    (∀ j, j + (pattern parts).length ≤ T.length →
      HammingLE k ((T.drop j).take (pattern parts).length) (pattern parts) →
      ∃ S ∈ scheme, S.Accepts fun i => hammingErrors (parts i) T (j + partStart parts i)) ∧
    (0 < p → ∀ a b, (editDistance (pattern parts) (T.extract a b)).ret.distance ≤ k →
      ∃ S ∈ scheme, ∃ pieces : Fin p → List α, pattern pieces = T.extract a b ∧
        S.Accepts fun i => (editDistance (parts i) (pieces i)).ret.distance) := by
  refine ⟨fun j hj h => hS _ ?_, fun hp a b h => ?_⟩
  · rw [← hammingErrors_pattern]
    exact (hammingLE_take_drop_iff hj).1 h
  · obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨pieces, hw, hsum⟩ := exists_pieces_of_editDistance parts (T.extract a b)
    obtain ⟨S, hS', hacc⟩ := hS _ (hsum.trans h)
    exact ⟨S, hS', pieces, hw, hacc⟩

/-! ### The example for two errors and three parts -/

-- `S₁ = (123, 000, 022)`, with the parts numbered from `0`.
def exampleSearch₁ : Search 3 where
  order := Equiv.refl _
  lower := ![0, 0, 0]
  upper := ![0, 2, 2]
  ordConnected_image_Iic t := (ordConnected_image_Iic_iff _ t).2 (by revert t; decide)
  lower_le_upper := by decide
  monotone_lower := by unfold Monotone; decide
  monotone_upper := by unfold Monotone; decide

-- `S₂ = (321, 000, 012)`, with the parts numbered from `0`.
def exampleSearch₂ : Search 3 where
  order := Fin.revPerm
  lower := ![0, 0, 0]
  upper := ![0, 1, 2]
  ordConnected_image_Iic t := (ordConnected_image_Iic_iff _ t).2 (by revert t; decide)
  lower_le_upper := by decide
  monotone_lower := by unfold Monotone; decide
  monotone_upper := by unfold Monotone; decide

-- `S₃ = (213, 001, 012)`, with the parts numbered from `0`.
def exampleSearch₃ : Search 3 where
  order := Equiv.swap 0 1
  lower := ![0, 0, 1]
  upper := ![0, 1, 2]
  ordConnected_image_Iic t := (ordConnected_image_Iic_iff _ t).2 (by revert t; decide)
  lower_le_upper := by decide
  monotone_lower := by unfold Monotone; decide
  monotone_upper := by unfold Monotone; decide

-- The three searches of the example.
def exampleScheme : Set (Search 3) :=
  {exampleSearch₁, exampleSearch₂, exampleSearch₃}

/-- **A search scheme for two errors over three parts.** Write a search as (order, lower bounds,
upper bounds) with the parts numbered $1, 2, 3$. The three searches
$\mathcal{S}_1 = (123, 000, 022)$, $\mathcal{S}_2 = (321, 000, 012)$ and
$\mathcal{S}_3 = (213, 001, 012)$ form a search scheme for $k = 2$ errors over $p = 3$ parts:
each order has the connectivity property, the bounds of each search satisfy $L \le U$ and are
non-decreasing, and every distribution of at most two errors over the three parts is accepted by
one of the three searches. $\mathcal{S}_1$ matches $P_1$ exactly and extends to the right with up
to two errors; $\mathcal{S}_2$ matches $P_3$ exactly, then allows one error in $P_2$ and two in
total; $\mathcal{S}_3$ matches $P_2$ exactly, extends to the left with at most one error, then to
the right with between one and two errors in total.

Source: L. Renders, K. Marchal, J. Fostier, "Dynamic partitioning of search patterns for
approximate pattern matching using search schemes", iScience 24(7) (2021) 102687, Introduction. -/
theorem isSearchScheme_exampleScheme : IsSearchScheme 2 exampleScheme := by
  rw [isSearchScheme_iff_forall_fin]
  simp only [exampleScheme, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left]
  decide

/-! ### The pigeonhole strategy as a search scheme -/

-- The order of the search of the pigeonhole strategy that starts with part `i`: part `i`, then the
-- parts `i - 1, …, 0` to its left, then the parts `i + 1, …, p - 1` to its right.
def pigeonholeOrder {p : ℕ} (i : Fin p) : Equiv.Perm (Fin p) :=
  Function.Involutive.toPerm (fun t => if t ≤ i then ⟨i - t, by omega⟩ else t) (by
    intro t
    dsimp only
    by_cases h : t ≤ i
    · have h' : (⟨i - t, by omega⟩ : Fin p) ≤ i := by
        rw [Fin.le_iff_val_le_val]
        exact Nat.sub_le _ _
      rw [ite_eq_left h, ite_eq_left h']
      rw [Fin.le_iff_val_le_val] at h
      ext
      simp only
      omega
    · rw [ite_eq_right h, ite_eq_right h])

theorem val_pigeonholeOrder {p : ℕ} (i t : Fin p) :
    (pigeonholeOrder i t : ℕ) = if (t : ℕ) ≤ i then (i : ℕ) - t else t := by
  simp only [pigeonholeOrder, Function.Involutive.coe_toPerm]
  by_cases h : t ≤ i
  · rw [ite_eq_left h, ite_eq_left (Fin.le_iff_val_le_val.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (Fin.le_iff_val_le_val.2 h'))]

-- The search of the pigeonhole strategy for `k` errors over `k + 1` parts that starts with part
-- `i`: it matches part `i` with no error, then the other parts with at most `k` errors in all.
def pigeonholeSearch (k : ℕ) (i : Fin (k + 1)) : Search (k + 1) where
  order := pigeonholeOrder i
  lower _ := 0
  upper t := if t = 0 then 0 else k
  ordConnected_image_Iic t := by
    rw [ordConnected_image_Iic_iff]
    intro a b m ha hb h₁ h₂
    refine ⟨pigeonholeOrder i m, ?_, (pigeonholeOrder i).apply_symm_apply m⟩
    rw [Fin.le_iff_val_le_val] at ha hb h₁ h₂ ⊢
    rw [val_pigeonholeOrder] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ <;> omega
  lower_le_upper _ := Nat.zero_le _
  monotone_lower := monotone_const
  monotone_upper a b hab := by
    dsimp only
    by_cases ha : a = 0
    · rw [ite_eq_left ha]
      exact Nat.zero_le _
    · have hb : b ≠ 0 := fun hb => ha (Fin.le_zero_iff.1 (hb ▸ hab))
      rw [ite_eq_right ha, ite_eq_right hb]

-- The pigeonhole strategy is a search scheme: some part of `k + 1` has no error when there are at
-- most `k` in all, and the search that starts with that part accepts the distribution.
theorem isSearchScheme_range_pigeonholeSearch (k : ℕ) :
    IsSearchScheme k (Set.range (pigeonholeSearch k)) := by
  intro e he
  obtain ⟨i, hi⟩ := exists_eq_zero_of_sum_le he
  refine ⟨pigeonholeSearch k i, ⟨i, rfl⟩, fun t => ⟨Nat.zero_le _, ?_⟩⟩
  simp only [pigeonholeSearch, Search.cumulative]
  split_ifs with ht
  · subst ht
    have h0 : Iic (0 : Fin (k + 1)) = {0} := by
      ext s
      simp
    have hord : pigeonholeOrder i 0 = i := Fin.ext (by rw [val_pigeonholeOrder]; simp)
    rw [h0, sum_singleton, hord, hi]
  · calc ∑ s ∈ Iic t, e (pigeonholeOrder i s) ≤ ∑ s, e (pigeonholeOrder i s) :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ s, e s := Equiv.sum_comp _ e
      _ ≤ k := he

end Cslib.Bioinformatics.Indexing.SearchSchemes
