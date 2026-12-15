/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.Extraction
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.SuffixTree
public import Domains.Biology.ComputationalBiology.IrredundantCommonSubwords.SuffixTreeExists
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree
public import Mathlib.Data.Set.Card

/-! # Irredundant common subwords and matching statistics

For lists `s₁` and `s₂`, the matching statistics of `s₁` against `s₂` are the superimposed scores
of the irredundant common subwords, an irredundant common subword with an uncovered occurrence in
`s₁` cannot be omitted, and there are at most `|s₁| + |s₂|` irredundant common subwords. On any
compact generalized suffix tree of `s₁` and `s₂`, which exists, the extraction machine of
`extract` halts within `32 * (|s₁| + |s₂| + 1)` transitions and `64 * (|s₁| + |s₂| + 1)` cells and
outputs distinct nodes whose words are exactly the irredundant common subwords.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Definition 1, Proposition 1 and
"Discovery of the irredundant common subwords", https://doi.org/10.1186/1748-7188-7-34.
-/

@[expose] public section

namespace WantedExt.Biology.IrredundantCommonSubwordsWanted

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.StringMatching (MatchAt occurrences mem_occurrences_iff)
open Domains.Biology.ComputationalBiology.IrredundantCommonSubwords

/-! ### Irredundant common subwords by positions -/

section Words

variable {α : Type*} [DecidableEq α]

-- The positions where an uncovered occurrence of a common subword starts.
def StartsUncovered (l : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < l k ∧ (k = 0 ∨ l (k - 1) ≤ l k)

omit [DecidableEq α] in
-- An uncovered occurrence starts at a position before the end of the string.
theorem lt_length_of_matchAt {w s : List α} {k : ℕ} (hw : w ≠ []) (hk : MatchAt w s k) :
    k < s.length := by
  have h1 := hk.2.length_le
  have h2 := List.length_pos_iff.mpr hw
  simp only [List.length_drop] at h1
  omega

-- The irredundant common subwords are the longest matches at the positions of `s₁` or `s₂`
-- where an uncovered occurrence starts.
theorem mem_irredundantSubwords_iff_starts (s₁ s₂ w : List α) :
    w ∈ irredundantSubwords s₁ s₂ ↔
      (∃ k < s₁.length, StartsUncovered (matchingStatistic s₁ s₂) k ∧
        w = (s₁.drop k).take (matchingStatistic s₁ s₂ k)) ∨
      (∃ k < s₂.length, StartsUncovered (matchingStatistic s₂ s₁) k ∧
        w = (s₂.drop k).take (matchingStatistic s₂ s₁ k)) := by
  constructor
  · intro hw
    obtain ⟨hwc, ⟨k, hk, hc⟩ | ⟨k, hk, hc⟩⟩ := mem_irredundantSubwords.mp hw
    · have hk' := (mem_occurrences_iff _ _ _).mp hk
      exact Or.inl ⟨k, lt_length_of_matchAt hwc.1 hk',
        exists_not_isCovered_iff.mp ⟨w, hwc, hk, hc⟩,
        eq_take_matchingStatistic_of_not_isCovered hwc hk' hc⟩
    · have hk' := (mem_occurrences_iff _ _ _).mp hk
      have hc' := isCovered_comm.not.mp hc
      exact Or.inr ⟨k, lt_length_of_matchAt hwc.1 hk',
        exists_not_isCovered_iff.mp ⟨w, hwc.symm, hk, hc'⟩,
        eq_take_matchingStatistic_of_not_isCovered hwc.symm hk' hc'⟩
  · rintro (⟨k, -, hs, rfl⟩ | ⟨k, -, hs, rfl⟩)
    · obtain ⟨w', hw'c, hk, hc⟩ := exists_not_isCovered_iff.mpr hs
      have hk' := (mem_occurrences_iff _ _ _).mp hk
      rw [← eq_take_matchingStatistic_of_not_isCovered hw'c hk' hc]
      exact mem_irredundantSubwords.mpr ⟨hw'c, Or.inl ⟨k, hk, hc⟩⟩
    · obtain ⟨w', hw'c, hk, hc⟩ := exists_not_isCovered_iff.mpr hs
      have hk' := (mem_occurrences_iff _ _ _).mp hk
      rw [← eq_take_matchingStatistic_of_not_isCovered hw'c hk' hc, irredundantSubwords_comm]
      exact mem_irredundantSubwords.mpr ⟨hw'c, Or.inl ⟨k, hk, hc⟩⟩

-- The end `k + l(k)` of the longest match at position `k` never decreases.
theorem matchingStatistic_le_succ (s₁ s₂ : List α) (k : ℕ) :
    matchingStatistic s₁ s₂ k ≤ matchingStatistic s₁ s₂ (k + 1) + 1 := by
  have hlen := length_take_matchingStatistic s₁ s₂ k
  have hpre : ((s₁.drop k).take (matchingStatistic s₁ s₂ k)).drop 1 <+: s₁.drop (k + 1) := by
    have h := (List.take_prefix (matchingStatistic s₁ s₂ k) (s₁.drop k)).drop 1
    rwa [List.drop_drop] at h
  have hinf : ((s₁.drop k).take (matchingStatistic s₁ s₂ k)).drop 1 <:+: s₂ :=
    (List.drop_suffix _ _).isInfix.trans (take_matchingStatistic_isInfix s₁ s₂ k)
  have h := (isInfix_iff_length_le_matchingStatistic hpre).mp hinf
  rw [List.length_drop, hlen] at h
  omega

-- The furthest end of the longest matches at the positions before `i`.
def furthestEnd (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (furthestEnd l i) (i + l i)

-- The machine's marking test at position `k`.
def MarksAt (l : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < l k ∧ furthestEnd l k < k + l k

theorem furthestEnd_succ {l : ℕ → ℕ} (hmono : ∀ k, l k ≤ l (k + 1) + 1) (k : ℕ) :
    furthestEnd l (k + 1) = k + l k := by
  induction k with
  | zero => simp [furthestEnd]
  | succ k ih =>
    rw [furthestEnd, ih]
    have := hmono k
    omega

theorem marksAt_iff {l : ℕ → ℕ} (hmono : ∀ k, l k ≤ l (k + 1) + 1) (k : ℕ) :
    MarksAt l k ↔ StartsUncovered l k := by
  unfold MarksAt StartsUncovered
  cases k with
  | zero => simp [furthestEnd]
  | succ k =>
    rw [furthestEnd_succ hmono]
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

end Words

/-! ### The allocation passes -/

section Allocation

variable {t : Array TreeNode} {n m : ℕ}

-- The state at the start of the colour pass: every cell allocated and zero.
def StartColour (t : Array TreeNode) (n m : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 3 ∧ x.index = 0 ∧ x.furthest = 0 ∧
    x.masks.size = t.size ∧ (∀ u, x.masks.getD u (false, false) = (false, false)) ∧
    x.best.size = t.size ∧ (∀ u, x.best.getD u 0 = 0) ∧
    x.marked.size = t.size ∧ (∀ u, x.marked.getD u false = false) ∧
    x.first.size = n + 1 ∧ (∀ k, x.first.getD k 0 = 0) ∧
    x.second.size = m + 1 ∧ (∀ k, x.second.getD k 0 = 0) ∧ x.output = []

-- The pass allocating the node cells, after `i` transitions.
def Alloc0 (i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 0 ∧ x.index = i ∧ x.furthest = 0 ∧
    x.masks.size = i ∧ (∀ u, x.masks.getD u (false, false) = (false, false)) ∧
    x.best.size = i ∧ (∀ u, x.best.getD u 0 = 0) ∧
    x.marked.size = i ∧ (∀ u, x.marked.getD u false = false) ∧
    x.first = #[] ∧ x.second = #[] ∧ x.output = []

-- The pass allocating the cells of the first string, after `i` transitions.
def Alloc1 (T i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 1 ∧ x.index = i ∧ x.furthest = 0 ∧
    x.masks.size = T ∧ (∀ u, x.masks.getD u (false, false) = (false, false)) ∧
    x.best.size = T ∧ (∀ u, x.best.getD u 0 = 0) ∧
    x.marked.size = T ∧ (∀ u, x.marked.getD u false = false) ∧
    x.first.size = i ∧ (∀ k, x.first.getD k 0 = 0) ∧ x.second = #[] ∧ x.output = []

-- The pass allocating the cells of the second string, after `i` transitions.
def Alloc2 (T n i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 2 ∧ x.index = i ∧ x.furthest = 0 ∧
    x.masks.size = T ∧ (∀ u, x.masks.getD u (false, false) = (false, false)) ∧
    x.best.size = T ∧ (∀ u, x.best.getD u 0 = 0) ∧
    x.marked.size = T ∧ (∀ u, x.marked.getD u false = false) ∧
    x.first.size = n + 1 ∧ (∀ k, x.first.getD k 0 = 0) ∧
    x.second.size = i ∧ (∀ k, x.second.getD k 0 = 0) ∧ x.output = []

theorem getD_empty {β : Type*} (d : β) (j : ℕ) : (#[] : Array β).getD j d = d := by
  simp

theorem alloc0_default : Alloc0 0 default :=
  ⟨rfl, rfl, rfl, rfl, fun u => getD_empty _ u, rfl, fun u => getD_empty _ u, rfl,
    fun u => getD_empty _ u, rfl, rfl, rfl⟩

theorem alloc0_step {i : ℕ} {x : ExtractionState} (hi : i < t.size) (h : Alloc0 i x) :
    Alloc0 (i + 1) (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, h1, h2, ho⟩ := h
  rw [step_phase0 hp, ite_eq_left (by rw [hidx]; exact hi)]
  refine ⟨hp, by simp [hidx], hf, by simp [hms], ?_, by simp [hbs], ?_, by simp [hks], ?_,
    h1, h2, ho⟩
  · intro u
    rw [getD_push]
    split_ifs <;> first | rfl | exact hm u
  · intro u
    rw [getD_push]
    split_ifs <;> first | rfl | exact hb u
  · intro u
    rw [getD_push]
    split_ifs <;> first | rfl | exact hk u

theorem alloc0_last {x : ExtractionState} (h : Alloc0 t.size x) :
    Alloc1 t.size 0 (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, h1, h2, ho⟩ := h
  rw [step_phase0 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  exact ⟨by simp [nextPass, hp], rfl, rfl, hms, hm, hbs, hb, hks, hk, by simp [nextPass, h1],
    fun k => by simp [nextPass, h1], h2, ho⟩

theorem alloc1_step {i : ℕ} {x : ExtractionState} (hi : i < n + 1) (h : Alloc1 t.size i x) :
    Alloc1 t.size (i + 1) (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, hfs, hfi, h2, ho⟩ := h
  rw [step_phase1 hp, ite_eq_left (by rw [hidx]; exact hi)]
  refine ⟨hp, by simp [hidx], hf, hms, hm, hbs, hb, hks, hk, by simp [hfs], ?_, h2, ho⟩
  intro u
  rw [getD_push]
  split_ifs <;> first | rfl | exact hfi u

theorem alloc1_last {x : ExtractionState} (h : Alloc1 t.size (n + 1) x) :
    Alloc2 t.size n 0 (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, hfs, hfi, h2, ho⟩ := h
  rw [step_phase1 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  exact ⟨by simp [nextPass, hp], rfl, rfl, hms, hm, hbs, hb, hks, hk, hfs, hfi,
    by simp [nextPass, h2], fun k => by simp [nextPass, h2], ho⟩

theorem alloc2_step {i : ℕ} {x : ExtractionState} (hi : i < m + 1) (h : Alloc2 t.size n i x) :
    Alloc2 t.size n (i + 1) (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, hfs, hfi, hss, hsi, ho⟩ := h
  rw [step_phase2 hp, ite_eq_left (by rw [hidx]; exact hi)]
  refine ⟨hp, by simp [hidx], hf, hms, hm, hbs, hb, hks, hk, hfs, hfi, by simp [hss], ?_, ho⟩
  intro u
  rw [getD_push]
  split_ifs <;> first | rfl | exact hsi u

theorem alloc2_last {x : ExtractionState} (h : Alloc2 t.size n (m + 1) x) :
    StartColour t n m (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hbs, hb, hks, hk, hfs, hfi, hss, hsi, ho⟩ := h
  rw [step_phase2 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  exact ⟨by simp [nextPass, hp], rfl, rfl, hms, hm, hbs, hb, hks, hk, hfs, hfi, hss, hsi, ho⟩

theorem startColour_run :
    StartColour t n m
      ((extractionStep t n m)^[(m + 2) + (n + 2) + (t.size + 1)] default) := by
  have hA := iterate_invariant (extractionStep t n m) (fun i y => Alloc0 i y) t.size default
    alloc0_default (fun i y hi hy => alloc0_step hi hy) t.size le_rfl
  have hB : Alloc1 t.size 0 ((extractionStep t n m)^[t.size + 1] default) := by
    rw [Function.iterate_succ_apply']
    exact alloc0_last hA
  have hC := iterate_invariant (extractionStep t n m) (fun i y => Alloc1 t.size i y) (n + 1) _
    hB (fun i y hi hy => alloc1_step hi hy) (n + 1) le_rfl
  have hD : Alloc2 t.size n 0
      ((extractionStep t n m)^[n + 2] ((extractionStep t n m)^[t.size + 1] default)) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply' (extractionStep t n m)
      (n + 1) ((extractionStep t n m)^[t.size + 1] default)]
    exact alloc1_last hC
  have hE := iterate_invariant (extractionStep t n m) (fun i y => Alloc2 t.size n i y) (m + 1) _
    hD (fun i y hi hy => alloc2_step hi hy) (m + 1) le_rfl
  rw [Function.iterate_add_apply (extractionStep t n m) ((m + 2) + (n + 2)) (t.size + 1),
    Function.iterate_add_apply (extractionStep t n m) (m + 2) (n + 2),
    show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply' (extractionStep t n m)
      (m + 1) ((extractionStep t n m)^[n + 2] ((extractionStep t n m)^[t.size + 1] default))]
  exact alloc2_last hE

end Allocation

/-! ### The colour pass -/

section ColourPass

variable {α : Type*} {s₁ s₂ : List α} {t : Array TreeNode} {n m : ℕ}

-- The component of a mask for the string selected by `b`.
def sel (b : Bool) (p : Bool × Bool) : Bool := if b then p.2 else p.1

theorem sel_or (b : Bool) (p c : Bool × Bool) :
    sel b (p.1 || c.1, p.2 || c.2) = (sel b p || sel b c) := by
  cases b <;> rfl

-- The colours recorded once the nodes `≥ s` are processed: final at those nodes, and gathered
-- from the processed children at the others.
def MaskSpec (t : Array TreeNode) (s : ℕ) (b : Bool) (u : ℕ) : Prop :=
  (s ≤ u ∧ HasColour t b u) ∨
    (u < s ∧ ∃ w, s ≤ w ∧ w < t.size ∧ w ≠ 0 ∧ (t.getD w default).parent = u ∧ HasColour t b w)

theorem maskSpec_of_le {s u : ℕ} {b : Bool} (h : s ≤ u) : MaskSpec t s b u ↔ HasColour t b u := by
  unfold MaskSpec
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact h'
    · omega
  · intro h'
    exact Or.inl ⟨h, h'⟩

theorem maskSpec_of_lt {s u : ℕ} {b : Bool} (h : u < s) :
    MaskSpec t s b u ↔
      ∃ w, s ≤ w ∧ w < t.size ∧ w ≠ 0 ∧ (t.getD w default).parent = u ∧ HasColour t b w := by
  unfold MaskSpec
  constructor
  · rintro (⟨h', -⟩ | ⟨-, h'⟩)
    · omega
    · exact h'
  · intro h'
    exact Or.inr ⟨h, h'⟩

-- Writing the colours of node `v` keeps the recorded colours exact, with `v` now processed.
theorem maskWrite_spec (hT : GeneralizedSuffixTree s₁ s₂ t) {M : Array (Bool × Bool)}
    (hM : M.size = t.size) {v : ℕ} (hv : v < t.size)
    (hspec : ∀ b, ∀ u < t.size, sel b (M.getD u (false, false)) = true ↔ MaskSpec t (v + 1) b u)
    {c : Bool × Bool} (hc : ∀ b, sel b c = true ↔ HasColour t b v) :
    ∀ b, ∀ u < t.size,
      sel b ((maskWrite t M v c).getD u (false, false)) = true ↔ MaskSpec t v b u := by
  intro b u hu
  have hvM : v < M.size := hM ▸ hv
  unfold maskWrite
  by_cases hv0 : v = 0
  · subst hv0
    rw [ite_eq_left rfl, getD_setIfInBounds M hvM]
    by_cases hu0 : 0 = u
    · subst hu0
      rw [ite_eq_left rfl, hc b, maskSpec_of_le le_rfl]
    · rw [ite_eq_right hu0, hspec b u hu, maskSpec_of_le (by omega), maskSpec_of_le (by omega)]
  · rw [ite_eq_right hv0]
    obtain ⟨hpv, -, -⟩ := hT.parent_spec hv hv0
    have hM1 : (t.getD v default).parent < (M.setIfInBounds v c).size := by
      rw [Array.size_setIfInBounds]
      omega
    rw [getD_setIfInBounds _ hM1]
    by_cases hup : (t.getD v default).parent = u
    · subst hup
      rw [ite_eq_left rfl, sel_or, Bool.or_eq_true, getD_setIfInBounds M hvM,
        ite_eq_right (by omega), hspec b _ hu, hc b, maskSpec_of_lt (s := v + 1) (by omega),
        maskSpec_of_lt hpv]
      constructor
      · rintro (⟨w, hw, hwT, hw0, hwp, hwc⟩ | hvc)
        · exact ⟨w, by omega, hwT, hw0, hwp, hwc⟩
        · exact ⟨v, le_rfl, hv, hv0, rfl, hvc⟩
      · rintro ⟨w, hw, hwT, hw0, hwp, hwc⟩
        by_cases hwv : w = v
        · subst hwv
          exact Or.inr hwc
        · exact Or.inl ⟨w, by omega, hwT, hw0, hwp, hwc⟩
    · rw [ite_eq_right hup, getD_setIfInBounds M hvM]
      by_cases hvu : v = u
      · subst hvu
        rw [ite_eq_left rfl, hc b, maskSpec_of_le le_rfl]
      · rw [ite_eq_right hvu, hspec b u hu]
        by_cases hlt : v < u
        · rw [maskSpec_of_le (by omega), maskSpec_of_le (by omega)]
        · rw [maskSpec_of_lt (by omega), maskSpec_of_lt (by omega)]
          constructor
          · rintro ⟨w, hw, hwT, hw0, hwp, hwc⟩
            exact ⟨w, by omega, hwT, hw0, hwp, hwc⟩
          · rintro ⟨w, hw, hwT, hw0, hwp, hwc⟩
            by_cases hwv : w = v
            · subst hwv
              exact absurd hwp hup
            · exact ⟨w, by omega, hwT, hw0, hwp, hwc⟩

-- The colour pass after `i` transitions.
def ColourInv (t : Array TreeNode) (n m i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 3 ∧ x.index = i ∧ x.furthest = 0 ∧ x.masks.size = t.size ∧
    (∀ b, ∀ u < t.size,
      sel b (x.masks.getD u (false, false)) = true ↔ MaskSpec t (t.size - i) b u) ∧
    x.best.size = t.size ∧ (∀ u, x.best.getD u 0 = 0) ∧
    x.marked.size = t.size ∧ (∀ u, x.marked.getD u false = false) ∧
    x.first.size = n + 1 ∧ (∀ k, x.first.getD k 0 = 0) ∧
    x.second.size = m + 1 ∧ (∀ k, x.second.getD k 0 = 0) ∧ x.output = []

theorem colourInv_start {x : ExtractionState} (h : StartColour t n m x) :
    ColourInv t n m 0 x := by
  obtain ⟨hp, hidx, hf, hms, hm, hrest⟩ := h
  refine ⟨hp, hidx, hf, hms, ?_, hrest⟩
  intro b u hu
  rw [hm u, Nat.sub_zero, maskSpec_of_lt hu]
  constructor
  · intro h
    cases b <;> simp [sel] at h
  · rintro ⟨w, hw, hwT, -⟩
    omega

theorem colourInv_step (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {x : ExtractionState}
    (hi : i < t.size) (h : ColourInv t n m i x) :
    ColourInv t n m (i + 1) (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hf, hms, hm, hrest⟩ := h
  have hi' : x.index < t.size := by rw [hidx]; exact hi
  have hv : t.size - 1 - i < t.size := by omega
  have hs : t.size - i = (t.size - 1 - i) + 1 := by omega
  rw [hs] at hm
  -- The colours of the node written in this transition.
  have hb : ∀ b, sel b (x.masks.getD (t.size - 1 - i) (false, false)) = true ↔
      ∃ w, w < t.size ∧ w ≠ 0 ∧ (t.getD w default).parent = t.size - 1 - i ∧
        HasColour t b w := by
    intro b
    rw [hm b _ hv, maskSpec_of_lt (Nat.lt_succ_self _)]
    constructor
    · rintro ⟨w, -, hwT, hw0, hwp, hwc⟩
      exact ⟨w, hwT, hw0, hwp, hwc⟩
    · rintro ⟨w, hwT, hw0, hwp, hwc⟩
      have := (hT.parent_spec hwT hw0).1
      exact ⟨w, by omega, hwT, hw0, hwp, hwc⟩
  have hnew : ∀ c : Bool × Bool, (∀ b, sel b c = true ↔ HasColour t b (t.size - 1 - i)) →
      ColourInv t n m (i + 1)
        { x with
          index := x.index + 1,
          masks := maskWrite t x.masks (t.size - 1 - x.index) c } := by
    intro c hc
    refine ⟨hp, by simp [hidx], hf, by simp [size_maskWrite, hms], ?_, hrest⟩
    intro b u hu
    have := maskWrite_spec hT hms hv hm hc b u hu
    rw [show t.size - (i + 1) = t.size - 1 - i by omega]
    rw [hidx]
    exact this
  rw [← hidx] at hv hb
  cases hl : (t.getD (t.size - 1 - x.index) default).leaf with
  | none =>
    rw [step_phase3_none hp hi' hl]
    refine hnew _ fun b => ?_
    rw [← hidx, hT.hasColour_iff hv, hb b, hl]
    simp
  | some l =>
    obtain ⟨side, k⟩ := l
    rw [step_phase3_some hp hi' hl]
    refine hnew _ fun b => ?_
    rw [← hidx, hT.hasColour_iff hv, hl, ← hb b]
    cases b <;> cases side <;> simp [sel]

theorem colourInv_last {x : ExtractionState} (h : ColourInv t n m t.size x) :
    ∀ b, ∀ u < t.size,
      sel b ((extractionStep t n m x).masks.getD u (false, false)) = true ↔ HasColour t b u := by
  obtain ⟨hp, hidx, -, -, hm, -⟩ := h
  rw [step_phase3_ge hp (by rw [hidx]; exact lt_irrefl _)]
  intro b u hu
  rw [show (nextPass x).masks = x.masks from rfl, hm b u hu, Nat.sub_self,
    maskSpec_of_le (Nat.zero_le _)]

end ColourPass

/-! ### The pass of the deepest mixed ancestors -/

section BestPass

variable {α : Type*} {s₁ s₂ : List α} {t : Array TreeNode}

-- The forward pass after `i` transitions.
def BestInv (s₁ s₂ : List α) (t : Array TreeNode) (i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 4 ∧ x.index = i ∧ x.furthest = 0 ∧ x.masks.size = t.size ∧
    (∀ b, ∀ u < t.size, sel b (x.masks.getD u (false, false)) = true ↔ HasColour t b u) ∧
    x.best.size = t.size ∧
    (∀ u < t.size, x.best.getD u 0 = if u < i then bestNode t u else 0) ∧
    x.first.size = s₁.length + 1 ∧
    (∀ k ≤ s₁.length, x.first.getD k 0 =
      if leafNode t false k < i then bestNode t (leafNode t false k) else 0) ∧
    x.second.size = s₂.length + 1 ∧
    (∀ k ≤ s₂.length, x.second.getD k 0 =
      if leafNode t true k < i then bestNode t (leafNode t true k) else 0) ∧
    x.marked.size = t.size ∧ (∀ u, x.marked.getD u false = false) ∧ x.output = []

theorem bestInv_start {x : ExtractionState}
    (h : ColourInv t s₁.length s₂.length t.size x) :
    BestInv s₁ s₂ t 0 (extractionStep t s₁.length s₂.length x) := by
  have hmask := colourInv_last h
  obtain ⟨hp, hidx, hf, hms, -, hbs, hb, hks, hk, hfs, hfi, hss, hsi, ho⟩ := h
  rw [step_phase3_ge hp (by rw [hidx]; exact lt_irrefl _)] at hmask ⊢
  refine ⟨by simp [nextPass, hp], rfl, rfl, hms, hmask, hbs, fun u _ => ?_, hfs, fun k _ => ?_,
    hss, fun k _ => ?_, hks, hk, ho⟩
  · simp only [nextPass, hb, Nat.not_lt_zero, ↓reduceIte]
  · simp only [nextPass, hfi, Nat.not_lt_zero, ↓reduceIte]
  · simp only [nextPass, hsi, Nat.not_lt_zero, ↓reduceIte]

-- A node other than the leaf of a suffix.
theorem GeneralizedSuffixTree.leafNode_ne (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {c : Bool}
    {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length)
    (h : (t.getD i default).leaf ≠ some (c, k)) : leafNode t c k ≠ i := by
  intro he
  exact h (he ▸ (hT.leafNode_spec hk).2)

theorem ite_lt_succ {β : Type*} (a b : β) {j i : ℕ} (hj : j ≠ i) :
    (if j < i + 1 then a else b) = (if j < i then a else b) := by
  simp only [show j < i + 1 ↔ j < i by omega]

theorem bestValue_eq (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {x : ExtractionState}
    (h : BestInv s₁ s₂ t i x) (hi : i < t.size) : bestValue t x i = bestNode t i := by
  obtain ⟨-, -, -, -, hmask, -, hbest, -⟩ := h
  have hmix : ((x.masks.getD i (false, false)).1 && (x.masks.getD i (false, false)).2) = true ↔
      IsMixed t i := by
    rw [Bool.and_eq_true]
    exact and_congr (hmask false i hi) (hmask true i hi)
  unfold bestValue
  by_cases hm : IsMixed t i
  · rw [ite_eq_left (hmix.mpr hm), bestNode_of_isMixed hm]
  · rw [ite_eq_right (fun h => hm (hmix.mp h))]
    by_cases h0 : i = 0
    · subst h0
      rw [hT.root_parent, hbest 0 hi, ite_eq_right (lt_irrefl 0), bestNode_zero]
    · have hp := (hT.parent_spec hi h0).1
      rw [hbest _ (lt_trans hp hi), ite_eq_left hp, hT.bestNode_of_not_isMixed hi h0 hm]

-- The new entries of `best` after the transition at node `i`.
theorem best_getD_succ {i : ℕ} {B : Array ℕ} (hB : B.size = t.size) (hi : i < t.size)
    (hbest : ∀ u < t.size, B.getD u 0 = if u < i then bestNode t u else 0) :
    ∀ u < t.size, (B.setIfInBounds i (bestNode t i)).getD u 0 =
      if u < i + 1 then bestNode t u else 0 := by
  intro u hu
  rw [getD_setIfInBounds B (hB ▸ hi)]
  by_cases hiu : i = u
  · subst hiu
    simp
  · rw [ite_eq_right hiu, hbest u hu, ite_lt_succ _ _ (Ne.symm hiu)]

theorem bestInv_step (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {x : ExtractionState}
    (hi : i < t.size) (h : BestInv s₁ s₂ t i x) :
    BestInv s₁ s₂ t (i + 1) (extractionStep t s₁.length s₂.length x) := by
  have key := bestValue_eq hT h hi
  obtain ⟨hp, hidx, hf, hms, hmask, hbs, hbest, hfs, hfi, hss, hsi, hks, hk, ho⟩ := h
  have hi' : x.index < t.size := by rw [hidx]; exact hi
  have hnew := best_getD_succ hbs hi hbest
  -- Entries for suffixes whose leaf is not node `i` keep their values.
  have hkeep : ∀ c k, k ≤ (sourceString s₁ s₂ c).length →
      (t.getD i default).leaf ≠ some (c, k) → ∀ v : ℕ,
        (if leafNode t c k < i + 1 then v else 0) = (if leafNode t c k < i then v else 0) :=
    fun c k hk hne v => ite_lt_succ _ _ (hT.leafNode_ne hk hne)
  cases hl : (t.getD i default).leaf with
  | none =>
    rw [← hidx] at hl
    rw [step_phase4_none hp hi' hl, hidx, key]
    rw [hidx] at hl
    refine ⟨hp, rfl, hf, hms, hmask, by simp [hbs], hnew, hfs, fun k hk => ?_, hss,
      fun k hk => ?_, hks, hk, ho⟩
    · rw [hfi k hk, hkeep false k (by rw [sourceString_false]; exact hk) (by rw [hl]; simp)]
    · rw [hsi k hk, hkeep true k (by rw [sourceString_true]; exact hk) (by rw [hl]; simp)]
  | some l =>
    obtain ⟨side, k₀⟩ := l
    have hk₀ := (hT.leaf_spec hi hl).1
    have hℓ := hT.eq_leafNode hi hl
    cases side
    · rw [sourceString_false] at hk₀
      rw [← hidx] at hl
      rw [step_phase4_false hp hi' hl, hidx, key]
      rw [hidx] at hl
      refine ⟨hp, rfl, hf, hms, hmask, by simp [hbs], hnew, by simp [hfs], fun k hk => ?_, hss,
        fun k hk => ?_, hks, hk, ho⟩
      · change (x.first.setIfInBounds k₀ (bestNode t i)).getD k 0 = _
        rw [getD_setIfInBounds _ (by rw [hfs]; omega)]
        by_cases hkk : k₀ = k
        · subst hkk
          rw [ite_eq_left rfl, ← hℓ, ite_eq_left (Nat.lt_succ_self _)]
        · rw [ite_eq_right hkk, hfi k hk,
            hkeep false k (by rw [sourceString_false]; exact hk) (by rw [hl]; simpa using hkk)]
      · rw [hsi k hk, hkeep true k (by rw [sourceString_true]; exact hk) (by rw [hl]; simp)]
    · rw [sourceString_true] at hk₀
      rw [← hidx] at hl
      rw [step_phase4_true hp hi' hl, hidx, key]
      rw [hidx] at hl
      refine ⟨hp, rfl, hf, hms, hmask, by simp [hbs], hnew, hfs, fun k hk => ?_,
        by simp [hss], fun k hk => ?_, hks, hk, ho⟩
      · rw [hfi k hk, hkeep false k (by rw [sourceString_false]; exact hk) (by rw [hl]; simp)]
      · change (x.second.setIfInBounds k₀ (bestNode t i)).getD k 0 = _
        rw [getD_setIfInBounds _ (by rw [hss]; omega)]
        by_cases hkk : k₀ = k
        · subst hkk
          rw [ite_eq_left rfl, ← hℓ, ite_eq_left (Nat.lt_succ_self _)]
        · rw [ite_eq_right hkk, hsi k hk,
            hkeep true k (by rw [sourceString_true]; exact hk) (by rw [hl]; simpa using hkk)]

-- At the end of the forward pass, `first` and `second` hold the deepest mixed ancestors of the
-- leaves.
theorem bestInv_last (hT : GeneralizedSuffixTree s₁ s₂ t) {x : ExtractionState}
    (h : BestInv s₁ s₂ t t.size x) :
    (∀ k ≤ s₁.length, x.first.getD k 0 = bestNode t (leafNode t false k)) ∧
      ∀ k ≤ s₂.length, x.second.getD k 0 = bestNode t (leafNode t true k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hfi, -, hsi, -⟩ := h
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [hfi k hk,
      ite_eq_left (hT.leafNode_spec (c := false) (by rw [sourceString_false]; exact hk)).1]
  · rw [hsi k hk,
      ite_eq_left (hT.leafNode_spec (c := true) (by rw [sourceString_true]; exact hk)).1]

end BestPass

/-! ### The scans of the maximal intervals and the output pass -/

section ScanPass

variable {α : Type*} [DecidableEq α] {s₁ s₂ : List α} {t : Array TreeNode}

theorem GeneralizedSuffixTree.depth_first (hT : GeneralizedSuffixTree s₁ s₂ t) {k : ℕ}
    (hk : k ≤ s₁.length) :
    (t.getD (bestNode t (leafNode t false k)) default).depth = matchingStatistic s₁ s₂ k := by
  have h := hT.depth_bestNode (c := false) (k := k) (by rw [sourceString_false]; exact hk)
  simpa only [Bool.not_false, sourceString_false, sourceString_true] using h

theorem GeneralizedSuffixTree.depth_second (hT : GeneralizedSuffixTree s₁ s₂ t) {k : ℕ}
    (hk : k ≤ s₂.length) :
    (t.getD (bestNode t (leafNode t true k)) default).depth = matchingStatistic s₂ s₁ k := by
  have h := hT.depth_bestNode (c := true) (k := k) (by rw [sourceString_true]; exact hk)
  simpa only [Bool.not_true, sourceString_false, sourceString_true] using h

-- The scan of the maximal intervals of `s₁` after `i` transitions.
def Scan1Inv (s₁ s₂ : List α) (t : Array TreeNode) (i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 5 ∧ x.index = i ∧ x.furthest = furthestEnd (matchingStatistic s₁ s₂) i ∧
    (∀ k ≤ s₁.length, x.first.getD k 0 = bestNode t (leafNode t false k)) ∧
    (∀ k ≤ s₂.length, x.second.getD k 0 = bestNode t (leafNode t true k)) ∧
    x.output = [] ∧ x.marked.size = t.size ∧
    ∀ u < t.size, x.marked.getD u false = true ↔
      ∃ k < i, bestNode t (leafNode t false k) = u ∧ MarksAt (matchingStatistic s₁ s₂) k

-- The marks made by the scan of `s₁`.
def Marks1 (s₁ s₂ : List α) (t : Array TreeNode) (u : ℕ) : Prop :=
  ∃ k < s₁.length, bestNode t (leafNode t false k) = u ∧ MarksAt (matchingStatistic s₁ s₂) k

-- The scan of the maximal intervals of `s₂` after `i` transitions.
def Scan2Inv (s₁ s₂ : List α) (t : Array TreeNode) (i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 6 ∧ x.index = i ∧ x.furthest = furthestEnd (matchingStatistic s₂ s₁) i ∧
    (∀ k ≤ s₂.length, x.second.getD k 0 = bestNode t (leafNode t true k)) ∧
    x.output = [] ∧ x.marked.size = t.size ∧
    ∀ u < t.size, x.marked.getD u false = true ↔ Marks1 s₁ s₂ t u ∨
      ∃ k < i, bestNode t (leafNode t true k) = u ∧ MarksAt (matchingStatistic s₂ s₁) k

-- The marks made by the scan of `s₂`.
def Marks2 (s₁ s₂ : List α) (t : Array TreeNode) (u : ℕ) : Prop :=
  ∃ k < s₂.length, bestNode t (leafNode t true k) = u ∧ MarksAt (matchingStatistic s₂ s₁) k

-- Extending a scan by position `i`.
theorem exists_lt_succ_iff {P : ℕ → Prop} {i : ℕ} :
    (∃ k < i + 1, P k) ↔ (∃ k < i, P k) ∨ P i := by
  constructor
  · rintro ⟨k, hk, hp⟩
    by_cases hki : k = i
    · subst hki
      exact Or.inr hp
    · exact Or.inl ⟨k, by omega, hp⟩
  · rintro (⟨k, hk, hp⟩ | hp)
    · exact ⟨k, by omega, hp⟩
    · exact ⟨i, by omega, hp⟩

-- Marking one more node.
theorem marked_getD_iff {K : Array Bool} (hK : K.size = t.size) {β : ℕ} (hβ : β < t.size)
    (c : Prop) [Decidable c] {u : ℕ} :
    (if c then K.setIfInBounds β true else K).getD u false = true ↔
      K.getD u false = true ∨ (c ∧ β = u) := by
  by_cases hc : c
  · rw [ite_eq_left hc, getD_setIfInBounds K (hK ▸ hβ)]
    by_cases hβu : β = u
    · simp [hβu, hc]
    · simp [hβu]
  · simp [hc]

theorem scan1Inv_start {x : ExtractionState} (hT : GeneralizedSuffixTree s₁ s₂ t)
    (h : BestInv s₁ s₂ t t.size x) :
    Scan1Inv s₁ s₂ t 0 (extractionStep t s₁.length s₂.length x) := by
  obtain ⟨hfirst, hsecond⟩ := bestInv_last hT h
  obtain ⟨hp, hidx, -, -, -, -, -, -, -, -, -, hks, hk, ho⟩ := h
  rw [step_phase4_ge hp (by rw [hidx]; exact lt_irrefl _)]
  refine ⟨by simp [nextPass, hp], rfl, rfl, hfirst, hsecond, ho, hks, fun u _ => ?_⟩
  simp only [nextPass, hk u, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro k hk'
  omega

theorem scan1Inv_step (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {x : ExtractionState}
    (hi : i < s₁.length) (h : Scan1Inv s₁ s₂ t i x) :
    Scan1Inv s₁ s₂ t (i + 1) (extractionStep t s₁.length s₂.length x) := by
  obtain ⟨hp, hidx, hf, hfirst, hsecond, ho, hks, hmarked⟩ := h
  have e1 : x.first.getD x.index 0 = bestNode t (leafNode t false i) := by
    rw [hidx]
    exact hfirst i hi.le
  have hβ := hT.bestNode_lt_size
    (hT.leafNode_spec (c := false) (k := i) (by rw [sourceString_false]; exact hi.le)).1
  rw [step_phase5 hp, ite_eq_left (by rw [hidx]; exact hi), e1, hT.depth_first hi.le, hidx, hf]
  refine ⟨hp, rfl, rfl, hfirst, hsecond, ho, ?_, fun u hu => ?_⟩
  · change (if _ then _ else _ : Array Bool).size = _
    split_ifs <;> simp [hks]
  · change (if _ then _ else _ : Array Bool).getD u false = true ↔ _
    rw [marked_getD_iff hks hβ, hmarked u hu, exists_lt_succ_iff]
    constructor
    · rintro (h | ⟨hc, hβu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hβu, hc⟩
    · rintro (h | ⟨hβu, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, hβu⟩

theorem scan2Inv_start {x : ExtractionState} (h : Scan1Inv s₁ s₂ t s₁.length x) :
    Scan2Inv s₁ s₂ t 0 (extractionStep t s₁.length s₂.length x) := by
  obtain ⟨hp, hidx, -, -, hsecond, ho, hks, hmarked⟩ := h
  rw [step_phase5 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  refine ⟨by simp [nextPass, hp], rfl, rfl, hsecond, ho, hks, fun u hu => ?_⟩
  change x.marked.getD u false = true ↔ _
  rw [hmarked u hu]
  simp [Marks1]

theorem scan2Inv_step (hT : GeneralizedSuffixTree s₁ s₂ t) {i : ℕ} {x : ExtractionState}
    (hi : i < s₂.length) (h : Scan2Inv s₁ s₂ t i x) :
    Scan2Inv s₁ s₂ t (i + 1) (extractionStep t s₁.length s₂.length x) := by
  obtain ⟨hp, hidx, hf, hsecond, ho, hks, hmarked⟩ := h
  have e1 : x.second.getD x.index 0 = bestNode t (leafNode t true i) := by
    rw [hidx]
    exact hsecond i hi.le
  have hβ := hT.bestNode_lt_size
    (hT.leafNode_spec (c := true) (k := i) (by rw [sourceString_true]; exact hi.le)).1
  rw [step_phase6 hp, ite_eq_left (by rw [hidx]; exact hi), e1, hT.depth_second hi.le, hidx, hf]
  refine ⟨hp, rfl, rfl, hsecond, ho, ?_, fun u hu => ?_⟩
  · change (if _ then _ else _ : Array Bool).size = _
    split_ifs <;> simp [hks]
  · change (if _ then _ else _ : Array Bool).getD u false = true ↔ _
    rw [marked_getD_iff hks hβ, hmarked u hu, exists_lt_succ_iff]
    constructor
    · rintro ((h | h) | ⟨hc, hβu⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hβu, hc⟩)
    · rintro (h | h | ⟨hβu, hc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hc, hβu⟩

-- The output pass after `i` transitions, with the final marks `K`.
def OutInv (K : Array Bool) (i : ℕ) (x : ExtractionState) : Prop :=
  x.phase = 7 ∧ x.index = i ∧ x.marked = K ∧
    x.output = ((List.range i).filter fun v => K.getD v false).reverse

theorem outInv_start {x : ExtractionState} (h : Scan2Inv s₁ s₂ t s₂.length x) :
    OutInv x.marked 0 (extractionStep t s₁.length s₂.length x) ∧
      x.marked.size = t.size ∧
      ∀ u < t.size, x.marked.getD u false = true ↔ Marks1 s₁ s₂ t u ∨ Marks2 s₁ s₂ t u := by
  obtain ⟨hp, hidx, -, -, hout, hks, hmarked⟩ := h
  rw [step_phase6 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  exact ⟨⟨by simp [nextPass, hp], rfl, rfl, by simp [nextPass, hout]⟩, hks, hmarked⟩

theorem filter_range_succ (p : ℕ → Bool) (i : ℕ) :
    ((List.range (i + 1)).filter p).reverse =
      if p i then i :: ((List.range i).filter p).reverse
      else ((List.range i).filter p).reverse := by
  rw [List.range_succ, List.filter_append, List.reverse_append]
  cases h : p i <;> simp [h]

theorem outInv_step {K : Array Bool} {i : ℕ} {x : ExtractionState} (hi : i < t.size)
    (h : OutInv K i x) {n m : ℕ} : OutInv K (i + 1) (extractionStep t n m x) := by
  obtain ⟨hp, hidx, hK, ho⟩ := h
  rw [step_phase7 hp, ite_eq_left (by rw [hidx]; exact hi)]
  refine ⟨hp, by simp [hidx], hK, ?_⟩
  change (if x.marked.getD x.index false then x.index :: x.output else x.output) = _
  rw [hidx, hK, ho, filter_range_succ]

end ScanPass

/-! ### The whole run -/

section Run

variable {α : Type*} [DecidableEq α] {s₁ s₂ : List α} {t : Array TreeNode}

theorem GeneralizedSuffixTree.nodeWord_first (hT : GeneralizedSuffixTree s₁ s₂ t) {k : ℕ}
    (hk : k ≤ s₁.length) : nodeWord s₁ s₂ t (bestNode t (leafNode t false k)) =
      (s₁.drop k).take (matchingStatistic s₁ s₂ k) := by
  have h := hT.nodeWord_bestNode (c := false) (k := k) (by rw [sourceString_false]; exact hk)
  simpa only [Bool.not_false, sourceString_false, sourceString_true] using h

theorem GeneralizedSuffixTree.nodeWord_second (hT : GeneralizedSuffixTree s₁ s₂ t) {k : ℕ}
    (hk : k ≤ s₂.length) : nodeWord s₁ s₂ t (bestNode t (leafNode t true k)) =
      (s₂.drop k).take (matchingStatistic s₂ s₁ k) := by
  have h := hT.nodeWord_bestNode (c := true) (k := k) (by rw [sourceString_true]; exact hk)
  simpa only [Bool.not_true, sourceString_false, sourceString_true] using h

omit [DecidableEq α] in
theorem GeneralizedSuffixTree.nodeKey_eq_map_nodeWord (hT : GeneralizedSuffixTree s₁ s₂ t)
    {c : Bool} {k : ℕ} (hk : k ≤ (sourceString s₁ s₂ c).length) :
    nodeKey s₁ s₂ (t.getD (bestNode t (leafNode t c k)) default) =
      (nodeWord s₁ s₂ t (bestNode t (leafNode t c k))).map Sum.inl := by
  classical
  rw [hT.nodeWord_bestNode hk, hT.nodeKey_bestNode hk]

-- The state after the last transition: the output lists, in decreasing order, the nodes marked by
-- the two scans.
theorem GeneralizedSuffixTree.run_output (hT : GeneralizedSuffixTree s₁ s₂ t) :
    ∃ K : Array Bool, K.size = t.size ∧
      (∀ u < t.size, K.getD u false = true ↔ Marks1 s₁ s₂ t u ∨ Marks2 s₁ s₂ t u) ∧
      ((extractionStep t s₁.length s₂.length)^[4 * t.size + 2 * s₁.length + 2 * s₂.length + 10]
        default).output = ((List.range t.size).filter fun v => K.getD v false).reverse := by
  set f := extractionStep t s₁.length s₂.length with hf
  set A := (s₂.length + 2) + (s₁.length + 2) + (t.size + 1) with hA
  have h3 : StartColour t s₁.length s₂.length (f^[A] default) := startColour_run
  have hC := iterate_invariant f (fun i y => ColourInv t s₁.length s₂.length i y) t.size _
    (colourInv_start h3) (fun i y hi hy => colourInv_step hT hi hy) t.size le_rfl
  have h4 : BestInv s₁ s₂ t 0 (f^[t.size + 1] (f^[A] default)) := by
    rw [Function.iterate_succ_apply' f t.size (f^[A] default)]
    exact bestInv_start hC
  have hB := iterate_invariant f (BestInv s₁ s₂ t) t.size _ h4
    (fun i y hi hy => bestInv_step hT hi hy) t.size le_rfl
  have h5 : Scan1Inv s₁ s₂ t 0 (f^[t.size + 1] (f^[t.size + 1] (f^[A] default))) := by
    rw [Function.iterate_succ_apply' f t.size (f^[t.size + 1] (f^[A] default))]
    exact scan1Inv_start hT hB
  have hS1 := iterate_invariant f (Scan1Inv s₁ s₂ t) s₁.length _ h5
    (fun i y hi hy => scan1Inv_step hT hi hy) s₁.length le_rfl
  have h6 : Scan2Inv s₁ s₂ t 0
      (f^[s₁.length + 1] (f^[t.size + 1] (f^[t.size + 1] (f^[A] default)))) := by
    rw [Function.iterate_succ_apply' f s₁.length
      (f^[t.size + 1] (f^[t.size + 1] (f^[A] default)))]
    exact scan2Inv_start hS1
  have hS2 := iterate_invariant f (Scan2Inv s₁ s₂ t) s₂.length _ h6
    (fun i y hi hy => scan2Inv_step hT hi hy) s₂.length le_rfl
  obtain ⟨h7, hKs, hK⟩ := outInv_start hS2
  set K := (f^[s₂.length]
    (f^[s₁.length + 1] (f^[t.size + 1] (f^[t.size + 1] (f^[A] default))))).marked with hKdef
  have hO := iterate_invariant f (OutInv K) t.size _ h7
    (fun i y hi hy => outInv_step hi hy) t.size le_rfl
  refine ⟨K, hKs, hK, ?_⟩
  have hfinal : f^[4 * t.size + 2 * s₁.length + 2 * s₂.length + 10] default =
      f^[t.size + 1] (f^[s₂.length + 1] (f^[s₁.length + 1] (f^[t.size + 1]
        (f^[t.size + 1] (f^[A] default))))) := by
    simp only [← Function.iterate_add_apply]
    congr 1
    omega
  rw [hfinal, Function.iterate_succ_apply' f t.size (f^[s₂.length + 1] (f^[s₁.length + 1]
    (f^[t.size + 1] (f^[t.size + 1] (f^[A] default))))),
    Function.iterate_succ_apply' f s₂.length (f^[s₁.length + 1]
      (f^[t.size + 1] (f^[t.size + 1] (f^[A] default))))]
  obtain ⟨hp, hidx, -, ho⟩ := hO
  simp only [hf] at hp hidx ho ⊢
  rw [step_phase7 hp, ite_eq_right (by rw [hidx]; exact lt_irrefl _)]
  exact ho

theorem GeneralizedSuffixTree.extract_spec (hT : GeneralizedSuffixTree s₁ s₂ t) :
    let r := extract t s₁.length s₂.length
    r.1.phase = 8 ∧ r.1.output.Nodup ∧
      (∀ v ∈ r.1.output, v < t.size) ∧
      Set.InjOn (nodeWord s₁ s₂ t) {v | v ∈ r.1.output} ∧
      (∀ w : List α, w ∈ irredundantSubwords s₁ s₂ ↔
        ∃ v ∈ r.1.output, nodeWord s₁ s₂ t v = w) ∧
      r.2 ≤ 32 * (s₁.length + s₂.length + 1) ∧
      (∀ fuel : ℕ, extractionSpace t
        (extractionRun t s₁.length s₂.length fuel default).1 ≤
          64 * (s₁.length + s₂.length + 1)) := by
  have hsize := hT.size_le
  have hJ : 4 * t.size + 2 * s₁.length + 2 * s₂.length + 10 ≤
      32 * (s₁.length + s₂.length + 1) := by omega
  have hr : extract t s₁.length s₂.length =
      ((extractionStep t s₁.length s₂.length)^[4 * t.size + 2 * s₁.length + 2 * s₂.length + 10]
        default, 4 * t.size + 2 * s₁.length + 2 * s₂.length + 10) := by
    unfold extract
    rw [extractionRun_default, min_eq_right hJ]
  obtain ⟨K, hKs, hK, hout⟩ := hT.run_output
  have hmono₁ : ∀ k, matchingStatistic s₁ s₂ k ≤ matchingStatistic s₁ s₂ (k + 1) + 1 :=
    matchingStatistic_le_succ s₁ s₂
  have hmono₂ : ∀ k, matchingStatistic s₂ s₁ k ≤ matchingStatistic s₂ s₁ (k + 1) + 1 :=
    matchingStatistic_le_succ s₂ s₁
  have hmem : ∀ v, v ∈ ((List.range t.size).filter fun v => K.getD v false).reverse ↔
      v < t.size ∧ (Marks1 s₁ s₂ t v ∨ Marks2 s₁ s₂ t v) := by
    intro v
    rw [List.mem_reverse, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hv, hKv⟩
      exact ⟨hv, (hK v hv).mp hKv⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, (hK v hv).mpr h⟩
  -- Every output node is the deepest mixed ancestor of the leaf of a suffix.
  have hkey : ∀ v, Marks1 s₁ s₂ t v ∨ Marks2 s₁ s₂ t v →
      nodeKey s₁ s₂ (t.getD v default) = (nodeWord s₁ s₂ t v).map Sum.inl := by
    rintro v (⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩)
    · exact hT.nodeKey_eq_map_nodeWord (c := false) (by rw [sourceString_false]; omega)
    · exact hT.nodeKey_eq_map_nodeWord (c := true) (by rw [sourceString_true]; omega)
  dsimp only
  rw [hr]
  dsimp only
  refine ⟨run_phase_eq, ?_, ?_, ?_, ?_, hJ, fun fuel => ?_⟩
  · rw [hout]
    exact List.nodup_reverse.mpr ((List.nodup_range).filter _)
  · intro v hv
    rw [hout, hmem] at hv
    exact hv.1
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Set.mem_ofPred_eq, hout, hmem] at hv₁ hv₂
    refine hT.eq_of_nodeKey_eq hv₁.1 hv₂.1 ?_
    rw [hkey v₁ hv₁.2, hkey v₂ hv₂.2, heq]
  · intro w
    rw [mem_irredundantSubwords_iff_starts, hout]
    constructor
    · rintro (⟨k, hk, hs, rfl⟩ | ⟨k, hk, hs, rfl⟩)
      · refine ⟨bestNode t (leafNode t false k), ?_, hT.nodeWord_first hk.le⟩
        rw [hmem]
        exact ⟨hT.bestNode_lt_size (hT.leafNode_spec (c := false)
          (by rw [sourceString_false]; exact hk.le)).1,
          Or.inl ⟨k, hk, rfl, (marksAt_iff hmono₁ k).mpr hs⟩⟩
      · refine ⟨bestNode t (leafNode t true k), ?_, hT.nodeWord_second hk.le⟩
        rw [hmem]
        exact ⟨hT.bestNode_lt_size (hT.leafNode_spec (c := true)
          (by rw [sourceString_true]; exact hk.le)).1,
          Or.inr ⟨k, hk, rfl, (marksAt_iff hmono₂ k).mpr hs⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [hmem] at hv
      rcases hv.2 with ⟨k, hk, rfl, hm⟩ | ⟨k, hk, rfl, hm⟩
      · exact Or.inl ⟨k, hk, (marksAt_iff hmono₁ k).mp hm, hT.nodeWord_first hk.le⟩
      · exact Or.inr ⟨k, hk, (marksAt_iff hmono₂ k).mp hm, hT.nodeWord_second hk.le⟩
  · have := extractionSpace_run_le (t := t) (n := s₁.length) (m := s₂.length) fuel
    omega

end Run

/-! ### The theorem -/

/-- **Irredundant common subwords, matching statistics and their linear-time extraction.** For
lists `s₁` and `s₂`, with positions counted from `0`: the matching statistics of `s₁` against
`s₂` are the superimposed scores of the irredundant common subwords
(`matchingStatistic_eq_superimposedScore`); a common subword with an occurrence in `s₁` that is
not covered by other common subwords is irredundant and cannot be omitted
(`superimposedScore_erase_lt_matchingStatistic`); and there are at most
`s₁.length + s₂.length` irredundant common subwords (`card_irredundantSubwords_le`).

A compact generalized suffix tree of `s₁` and `s₂` exists, and on any such tree the specified
extraction machine halts in phase `8` within `32 * (s₁.length + s₂.length + 1)` bounded
instruction blocks, using at most `64 * (s₁.length + s₂.length + 1)` live RAM cells (as
`extractionSpace` counts them) at every intermediate state. It outputs distinct node IDs of the
tree whose words are pairwise distinct and are exactly the irredundant common subwords. Each
block has a fixed number of instructions in the word-RAM model, with words of logarithmic size.
Output consists of unique node descriptors; materializing all decoded word lists is outside the
bound. Tree construction is outside extraction, in particular the imported naive
`SuffixTree.suffixTree` constructor.

Source: M. Comin and D. Verzotto, "Alignment-free phylogeny of whole genomes using underlying
subwords", Algorithms for Molecular Biology 7 (2012), 34, Definition 1, Proposition 1 and
"Discovery of the irredundant common subwords", https://doi.org/10.1186/1748-7188-7-34. -/
public theorem matchingStatistics_eq_superposition_and_linear_extraction
    {α : Type*} [DecidableEq α] (s₁ s₂ : List α) :
    (∀ i : ℕ, matchingStatistic s₁ s₂ i =
      superimposedScore s₁ (irredundantSubwords s₁ s₂) i) ∧
    (∀ (w : List α) (k : ℕ), IsCommonSubword s₁ s₂ w → k ∈ occurrences w s₁ →
      ¬ IsCovered s₁ s₂ s₁ w k →
      w ∈ irredundantSubwords s₁ s₂ ∧
        superimposedScore s₁ ((irredundantSubwords s₁ s₂).erase w) k <
          matchingStatistic s₁ s₂ k) ∧
    (irredundantSubwords s₁ s₂).card ≤ s₁.length + s₂.length ∧
    (∃ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t) ∧
    (∀ t : Array TreeNode, GeneralizedSuffixTree s₁ s₂ t →
      let r := extract t s₁.length s₂.length
      r.1.phase = 8 ∧ r.1.output.Nodup ∧
      (∀ v ∈ r.1.output, v < t.size) ∧
      Set.InjOn (nodeWord s₁ s₂ t) {v | v ∈ r.1.output} ∧
      (∀ w : List α, w ∈ irredundantSubwords s₁ s₂ ↔
        ∃ v ∈ r.1.output, nodeWord s₁ s₂ t v = w) ∧
      r.2 ≤ 32 * (s₁.length + s₂.length + 1) ∧
      (∀ fuel : ℕ, extractionSpace t
        (extractionRun t s₁.length s₂.length fuel default).1 ≤
          64 * (s₁.length + s₂.length + 1))) :=
  ⟨fun i => matchingStatistic_eq_superimposedScore s₁ s₂ i,
    fun _ _ hw hk hc => superimposedScore_erase_lt_matchingStatistic hw hk hc,
    card_irredundantSubwords_le s₁ s₂, exists_generalizedSuffixTree,
    fun _ hT => hT.extract_spec⟩

end WantedExt.Biology.IrredundantCommonSubwordsWanted
