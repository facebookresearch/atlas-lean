/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Basic

/-!
# Common ordered refinements of label sets

Consider two lists of finite blocks, pairwise disjoint within each list. Only labels present
in both prefixes may be retained. A common ordered label refinement lists them without
repetition, nondecreasing in each list's block index. It may split a tie in either input.
The largest such subset has a prefix recurrence with weight the size of the actual block
intersection; tracing maximizing predecessors recovers a set of original labels.

Karpov et al., *A multi-labeled tree dissimilarity measure for comparing “clonal trees”
of tumor progression* (2019), [“Set alignment problem”](https://doi.org/10.1186/s13015-019-0152-9),
give this recurrence in Lemma 1. It computes the weak optimum above, not the optimum for
their boxed condition, which preserves all ties. For example, two labels tied in one list
but separated in the other can both be kept under the weak rule, but not under the boxed rule.
We use actual intersection sizes without proving the time or space bounds in Observation 1
or Lemma 2. We do not model tree edits.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LabelSetAlignment

variable {α : Type*} [DecidableEq α]

/-- First index of a block containing `a`, or the length of `S` if it is absent. -/
def position (S : List (Finset α)) (a : α) : ℕ := S.findIdx (a ∈ ·)

/-- In a list of pairwise disjoint finite blocks, membership in an in-bounds block is
 equivalent to having that first-occurrence index. -/
theorem position_eq_iff {S : List (Finset α)} (hs : S.Pairwise Disjoint)
    {i : ℕ} (hi : i < S.length) {a : α} : position S a = i ↔ a ∈ S[i] := by
  rw [position, List.findIdx_eq hi]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨And.left, fun ha => ⟨ha, fun j hj h => ?_⟩⟩
  exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp hs j i (by omega) hi hj) h ha

/-- The retained labels occur in both prefixes and have no pair of oppositely strict
 first-occurrence indices. Prefix lengths beyond an input are clipped to its length. -/
def Feasible (S P : List (Finset α)) (i j : ℕ) (A : Finset α) : Prop :=
  (∀ a ∈ A, position S a < min i S.length ∧ position P a < min j P.length) ∧
    ∀ a ∈ A, ∀ b ∈ A, position S a < position S b → position P a ≤ position P b

/-- The stronger boxed comparison for a retained set: relative non-strict comparisons of
 first block indices must agree in both directions, including ties. As a set-alignment
 constraint this is imposed on labels present in both lists of pairwise disjoint blocks. -/
def PreservesTies (S P : List (Finset α)) (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, position S a ≤ position S b ↔ position P a ≤ position P b

/-- If every retained label occurs in both prefixes and all non-strict comparisons of their
 first block indices agree, then the retained set is weakly feasible. -/
theorem PreservesTies.feasible {S P : List (Finset α)} {A : Finset α} {i j : ℕ}
    (h : PreservesTies S P A)
    (hmem : ∀ a ∈ A, position S a < min i S.length ∧ position P a < min j P.length) :
    Feasible S P i j A :=
  ⟨hmem, fun a ha b hb hab => (h a ha b hb).mp hab.le⟩

/-- For a finite label set present in both prefixes, absence of strict inversions is
 equivalent to its occupied cells forming a chain in the coordinatewise product order.
 Coordinates use first occurrence, hence unique membership positions for disjoint blocks. -/
theorem feasible_iff_isChain {S P : List (Finset α)} {i j : ℕ} {A : Finset α}
    (hmem : ∀ a ∈ A, position S a < min i S.length ∧ position P a < min j P.length) :
    Feasible S P i j A ↔
      IsChain (· ≤ ·) ((fun a => (position S a, position P a)) '' (A : Set α)) := by
  constructor
  · rintro hf _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    have hab := hf.2 a ha b hb
    have hba := hf.2 b hb a ha
    change (position S a ≤ position S b ∧ position P a ≤ position P b) ∨
      (position S b ≤ position S a ∧ position P b ≤ position P a)
    omega
  · intro hc
    refine ⟨hmem, fun a ha b hb hab => ?_⟩
    have h := hc.total (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    change (_ ≤ _ ∧ _ ≤ _) ∨ (_ ≤ _ ∧ _ ≤ _) at h
    omega

/-- A finite set is weakly feasible precisely when a duplicate-free listing of exactly its
 labels lies in both prefixes and is nondecreasing in both first block indices. For lists of
 pairwise disjoint finite blocks these are the unique membership indices. A tie may split. -/
theorem feasible_iff_common_refinement (S P : List (Finset α)) (i j : ℕ) (A : Finset α) :
    Feasible S P i j A ↔ ∃ l : List α, l.Nodup ∧ l.toFinset = A ∧
      (∀ a ∈ l, position S a < min i S.length ∧ position P a < min j P.length) ∧
      l.Pairwise (fun a b => position S a ≤ position S b ∧ position P a ≤ position P b) := by
  constructor
  · rintro ⟨hb, ho⟩
    let key (a : α) := position S a + position P a
    let leB (a b : α) := decide (key a ≤ key b)
    let l := A.toList.mergeSort leB
    have hm {a : α} : a ∈ l ↔ a ∈ A := List.mem_mergeSort.trans Finset.mem_toList
    refine ⟨l, (List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList,
      Finset.ext fun _ => List.mem_toFinset.trans hm, fun a ha => hb a (hm.mp ha), ?_⟩
    have ht : ∀ a b c, leB a b = true → leB b c = true → leB a c = true := by
      simpa [leB] using fun a b c => @Nat.le_trans (key a) (key b) (key c)
    have hall : ∀ a b, (leB a b || leB b a) = true := by simp [leB, le_total]
    have hp := List.pairwise_mergeSort ht hall A.toList
    apply hp.imp_of_mem
    intro a b ha hbb hkey
    have hab := ho a (hm.mp ha) b (hm.mp hbb)
    have hba := ho b (hm.mp hbb) a (hm.mp ha)
    have hk : position S a + position P a ≤ position S b + position P b := of_decide_eq_true hkey
    omega
  · rintro ⟨l, _, rfl, hb, hp⟩
    refine ⟨fun a ha => hb a (List.mem_toFinset.mp ha), ?_⟩
    intro a ha b hbb
    let R (x y : α) := position S x < position S y → position P x ≤ position P y
    have h₁ : l.Pairwise R := hp.imp fun h _ => h.2
    have h₂ : l.Pairwise (flip R) := hp.imp fun h hlt => (not_lt_of_ge h.1 hlt).elim
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ => fun h => (lt_irrefl _ h).elim)
      h₁ h₂ (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hbb)

/-- Dense prefix score table for lists of finite blocks: both axes start at zero. Each
 interior cell adds the actual block-intersection size to the greater of its two neighbors.
 The entries are weak alignment optima when each input has pairwise disjoint blocks. -/
def scoreTable (S P : List (Finset α)) : List (List ℕ) :=
  S.scanl (fun up B => P.zipIdx.scanl (fun west (C, j) =>
    max (up.getD (j + 1) 0) west + (B ∩ C).card) 0) (List.replicate (P.length + 1) 0)

private lemma scan_getD_succ {β γ : Type*} (f : β → γ → β) (z d : β) (l : List γ)
    {i : ℕ} (hi : i < l.length) :
    (l.scanl f z).getD (i + 1) d = f ((l.scanl f z).getD i d) l[i] := by
  have h₁ : i < (l.scanl f z).length := by simp; omega
  have h₂ : i + 1 < (l.scanl f z).length := by simpa using hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂, Option.getD_some, List.getElem_succ_scanl]

private lemma scan_getD_zero {β γ : Type*} (f : β → γ → β) (z d : β) (l : List γ) :
    (l.scanl f z).getD 0 d = z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_scanl_zero]; rfl

/-- Every column of the empty-row prefix has score zero, for arbitrary finite input blocks
 (out-of-range lookups also use zero). -/
theorem scoreTable_zero_row (S P : List (Finset α)) (j : ℕ) :
    ((scoreTable S P).getD 0 []).getD j 0 = 0 := by
  simp [scoreTable, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- For arbitrary lists of finite blocks, a lookup in column zero gives zero at every row
 index. Outside the table the default row is empty and the default score is zero. -/
theorem scoreTable_zero_col (S P : List (Finset α)) (i : ℕ) :
    ((scoreTable S P).getD i []).getD 0 0 = 0 := by
  cases i with
  | zero => exact scoreTable_zero_row S P 0
  | succ i =>
    by_cases hi : i < S.length
    · rw [scoreTable, scan_getD_succ _ _ _ _ hi, scan_getD_zero]
    · have h : (scoreTable S P).length ≤ i + 1 := by simp [scoreTable]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- For arbitrary lists of finite blocks and in-bounds `i,j`, the prefix score at `(i + 1,j + 1)`
 adds `|S[i] ∩ P[j]|` to the maximum of its north and west scores. -/
theorem scoreTable_succ (S P : List (Finset α)) {i j : ℕ} (hi : i < S.length)
    (hj : j < P.length) :
    let T := scoreTable S P
    (T.getD (i + 1) []).getD (j + 1) 0 =
      max ((T.getD i []).getD (j + 1) 0) ((T.getD (i + 1) []).getD j 0) + (S[i] ∩ P[j]).card := by
  dsimp only
  unfold scoreTable
  rw [scan_getD_succ _ _ _ _ hi, scan_getD_succ _ _ _ _ (by simpa using hj)]
  simp [List.getElem_zipIdx]

/-- For two lists of finite blocks, trace maximizing predecessors from `(i,j)`, preferring
 north on ties. Emit every label of each visited intersection, with multiplicity, without
 deduplicating. For in-bounds prefixes of pairwise disjoint blocks on each side, the result
 contains no repeated ID and attains the weak optimum. -/
def traceback (S P : List (Finset α)) (i j : ℕ) : Multiset α :=
  walk (scoreTable S P) i j
where
  walk (T : List (List ℕ)) : ℕ → ℕ → Multiset α
    | 0, _ | _ + 1, 0 => 0
    | i + 1, j + 1 =>
      let rest := if (T.getD (i + 1) []).getD j 0 ≤ (T.getD i []).getD (j + 1) 0 then
        walk T i (j + 1) else walk T (i + 1) j
      rest + ((S.getD i ∅ ∩ P.getD j ∅) : Finset α).val
  termination_by i j => i + j

/-- For in-bounds indices of two pairwise disjoint block families, their block intersection
 consists exactly of the common labels whose two membership indices equal those indices. -/
theorem mem_cell_iff {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) {i j : ℕ} (hi : i < S.length) (hj : j < P.length) {a : α} :
    a ∈ S[i] ∩ P[j] ↔ position S a = i ∧ position P a = j := by
  rw [Finset.mem_inter, position_eq_iff hs hi, position_eq_iff hp hj]

private lemma extend_corner {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) {i j r t : ℕ} (hi : i < S.length) (hj : j < P.length)
    (hr : r ≤ i + 1) (ht : t ≤ j + 1) (hprev : r ≤ i ∨ t ≤ j) {A : Finset α}
    (hA : Feasible S P r t A) :
    Feasible S P (i + 1) (j + 1) (A ∪ (S[i] ∩ P[j])) ∧ Disjoint A (S[i] ∩ P[j]) := by
  have hc := fun {a : α} => (mem_cell_iff hs hp hi hj (a := a)).mp
  refine ⟨⟨?_, ?_⟩, Finset.disjoint_left.mpr ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · have := hA.1 a h; omega
    · have := hc h; omega
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with h₁ | h₁ <;> rcases Finset.mem_union.mp hb with h₂ | h₂
    · exact hA.2 a h₁ b h₂ hab
    · have := hA.1 a h₁; have := hc h₂; omega
    · have := hc h₁; have := hA.1 b h₂; omega
    · have := hc h₁; have := hc h₂; omega
  · intro a ha h
    have := hA.1 a ha; have := hc h; omega

private lemma strip_corner {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) {i j : ℕ} (hi : i < S.length) (hj : j < P.length)
    {A : Finset α} (hA : Feasible S P (i + 1) (j + 1) A) :
    let B := A \ (S[i] ∩ P[j])
    Feasible S P i (j + 1) B ∨ Feasible S P (i + 1) j B := by
  dsimp only
  let B := A \ (S[i] ∩ P[j])
  have sub : B ⊆ A := Finset.sdiff_subset
  have order := fun a (ha : a ∈ B) b (hb : b ∈ B) => hA.2 a (sub ha) b (sub hb)
  by_cases row : ∃ a ∈ B, position S a = i
  · obtain ⟨a, ha, hai⟩ := row
    have hcorner := (Finset.mem_sdiff.mp ha).2
    have hja : position P a ≠ j := fun e => hcorner ((mem_cell_iff hs hp hi hj).mpr ⟨hai, e⟩)
    have hba := hA.1 a (sub ha)
    refine Or.inr ⟨fun b hb => ?_, order⟩
    have hbb := hA.1 b (sub hb)
    have hnb := (Finset.mem_sdiff.mp hb).2
    have hx : ¬ (position S b = i ∧ position P b = j) :=
      fun e => hnb ((mem_cell_iff hs hp hi hj).mpr e)
    have hab := order b hb a ha
    omega
  · refine Or.inl ⟨fun b hb => ?_, order⟩
    have hb' := hA.1 b (sub hb)
    have hxb : position S b ≠ i := fun e => row ⟨b, hb, e⟩
    omega

private lemma empty_of_axis {S P : List (Finset α)} {i j : ℕ} (hz : i = 0 ∨ j = 0)
    {A : Finset α} (hA : Feasible S P i j A) : A = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have := hA.1 a ha
  omega

/-- For in-bounds prefixes of lists of finite blocks, pairwise disjoint on each side, every
 subset of labels present in both prefixes without a strict inversion has cardinality at most
 the corresponding table entry. Ties in either list may split. -/
theorem card_le_score {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) (i j : ℕ) (hi : i ≤ S.length) (hj : j ≤ P.length)
    (A : Finset α) (hA : Feasible S P i j A) :
    A.card ≤ ((scoreTable S P).getD i []).getD j 0 := by
  match i, j with
  | 0, _ => simp [empty_of_axis (Or.inl rfl) hA]
  | _ + 1, 0 => simp [empty_of_axis (Or.inr rfl) hA]
  | i + 1, j + 1 =>
    have h := Finset.card_le_card_sdiff_add_card (s := A) (t := S[i] ∩ P[j])
    rw [scoreTable_succ S P (by omega) (by omega)]
    obtain hu | hl := strip_corner hs hp (by omega) (by omega) hA
    · have := card_le_score hs hp i (j + 1) (by omega) hj _ hu
      omega
    · have := card_le_score hs hp (i + 1) j hi (by omega) _ hl
      omega
termination_by i + j

private lemma extend_trace {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) {i j r t : ℕ} (hi : i < S.length) (hj : j < P.length)
    (hr : r ≤ i + 1) (ht : t ≤ j + 1) (hprev : r ≤ i ∨ t ≤ j) {w : Multiset α}
    (hw : w.Nodup) (hf : Feasible S P r t w.toFinset) :
    let v := w + (S[i] ∩ P[j]).val
    v.Nodup ∧ Feasible S P (i + 1) (j + 1) v.toFinset := by
  obtain ⟨h, hd⟩ := extend_corner hs hp hi hj hr ht hprev hf
  refine ⟨Multiset.nodup_add.mpr ⟨hw, (S[i] ∩ P[j]).nodup, Multiset.disjoint_left.mpr ?_⟩,
    by simpa only [Multiset.toFinset_add, Finset.val_toFinset] using h⟩
  exact fun ha => Finset.disjoint_left.mp hd (Multiset.mem_toFinset.mpr ha)

/-- For in-bounds prefixes of two lists of finite blocks pairwise disjoint within each list,
 traceback emits distinct original labels present in both prefixes, with no strict inversion.
 Their number equals the prefix score. Thus `card_le_score` bounds every weak competitor by
 the size of this witness, which admits a common ordering by `feasible_iff_common_refinement`. -/
theorem traceback_correct {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) (i j : ℕ) (hi : i ≤ S.length) (hj : j ≤ P.length) :
    let w := traceback S P i j
    w.Nodup ∧ Feasible S P i j w.toFinset ∧ w.card = ((scoreTable S P).getD i []).getD j 0 := by
  dsimp only
  match i, j with
  | 0, j => rw [scoreTable_zero_row]; simp [traceback, traceback.walk, Feasible]
  | i + 1, 0 => rw [scoreTable_zero_col]; simp [traceback, traceback.walk, Feasible]
  | i + 1, j + 1 =>
    have hi' : i < S.length := hi
    have hj' : j < P.length := hj
    let T := scoreTable S P
    let score (r t : ℕ) := (T.getD r []).getD t 0
    have eqn : traceback S P (i + 1) (j + 1) =
        (if score (i + 1) j ≤ score i (j + 1) then traceback S P i (j + 1)
        else traceback S P (i + 1) j) + (S[i] ∩ P[j]).val := by
      simp only [traceback, traceback.walk.eq_3, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj', Option.getD_some, score, T]
    rw [eqn, scoreTable_succ S P hi' hj']
    split
    · rename_i h
      obtain ⟨hn, hf, hc⟩ := traceback_correct hs hp i (j + 1) (by omega) hj
      obtain ⟨hn', hf'⟩ := extend_trace hs hp hi' hj' (by omega) (by omega) (Or.inl le_rfl) hn hf
      exact ⟨hn', hf', by rw [Multiset.card_add, Finset.card_val, hc, max_eq_left h]⟩
    · rename_i h
      obtain ⟨hn, hf, hc⟩ := traceback_correct hs hp (i + 1) j hi (by omega)
      obtain ⟨hn', hf'⟩ := extend_trace hs hp hi' hj' (by omega) (by omega) (Or.inr le_rfl) hn hf
      exact ⟨hn', hf', by
        rw [Multiset.card_add, Finset.card_val, hc, max_eq_right (le_of_not_ge h)]⟩
termination_by i + j

/-- For in-bounds prefixes of two lists of finite blocks, pairwise disjoint within each
 list, the table entry is the greatest cardinality of a subset present in both prefixes
 without a strict inversion. The maximum is attained by the labels returned by traceback. -/
theorem isGreatest_feasible_card {S P : List (Finset α)} (hs : S.Pairwise Disjoint)
    (hp : P.Pairwise Disjoint) (i j : ℕ) (hi : i ≤ S.length) (hj : j ≤ P.length) :
    IsGreatest (Finset.card '' {A | Feasible S P i j A})
      (((scoreTable S P).getD i []).getD j 0) := by
  obtain ⟨hn, hf, hc⟩ := traceback_correct hs hp i j hi hj
  refine ⟨⟨(traceback S P i j).toFinset, hf, (Multiset.toFinset_card_of_nodup hn).trans hc⟩, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact card_le_score hs hp i j hi hj A hA

end Cslib.Algorithms.Lean.LabelSetAlignment
