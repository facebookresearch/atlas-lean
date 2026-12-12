/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Bioinformatics.Assembly.VariableOrderDeBruijn
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Lex

import Mathlib.Data.Finset.Prod

/-!
# Navigation in a sentinel-padded variable-order BOSS matrix

This file proves the padded form of Boucher, Bowe, Gagie, Puglisi and Sadakane's
variable-order reduction (DCC 2015; arXiv:1411.2718v2, §§3–4). Terminal rows keep
nodes represented but do not supply sentinel-labelled edges. Complete chains of
prefix dummies supply the missing ordinary connections. The zero-order graph is
treated separately, because its one possible node has no last character.

The model and its theorem retain their original declaration names so that the
existing graph pages keep their links. No succinct representation or running
time bound for the queries is asserted.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.VariableOrderDeBruijnWanted

open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn (shorter lastchar)

/-- Labelled matrix rows, including terminal dummies, using edge-word length `K + 1`. -/
def rowEdges {α : Type*} (K : ℕ) (rows : List (List α)) :
    List ((List α × List α) × Option α) :=
  rows.flatMap fun w => (deBruijnEdges (K + 1) w).map fun e => (e, w.getLast?)

/-- Distinct order-`k` node labels represented by the maximum-order rows. -/
def nodes {α : Type*} [DecidableEq α] (K : ℕ) (rows : List (List α))
    (k : ℕ) : Finset (List α) :=
  ((rowEdges K rows).map fun e => shorter e.1.1 k).toFinset

/-- All represented order-`k` extensions of `v`, with duplicates removed. -/
def longer {α : Type*} [DecidableEq α] (K : ℕ) (rows : List (List α))
    (v : List α) (k : ℕ) : Finset (List α) :=
  (nodes K rows k).filter fun u => v <:+ u

/-- An ordinary labelled out-edge; terminal sentinel rows are absent edges. -/
def HasOutEdge {α : Type*} (K : ℕ) (sentinel : α) (rows : List (List α))
    (v : List α) (a : α) : Prop :=
  a ≠ sentinel ∧
    ∃ e ∈ rowEdges K rows, shorter e.1.1 v.length = v ∧ e.2 = some a

/-- Follow an ordinary labelled edge, returning `none` when it is absent. -/
noncomputable def forward {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) (v : List α) (a : α) : Option (List α) := by
  classical
  exact if HasOutEdge K sentinel rows v a then
    some (shorter (v ++ [a]) v.length) else none

/-- Distinct in-neighbours, excluding sentinel-labelled terminal rows. -/
def backward {α : Type*} [DecidableEq α] (K : ℕ) (sentinel : α)
    (rows : List (List α)) (v : List α) : Finset (List α) :=
  (((rowEdges K rows).filter fun e =>
    e.2 ≠ some sentinel ∧ shorter e.1.2 v.length = v).map
    fun e => shorter e.1.1 v.length).toFinset

/-- Select a maximum-order extension; `none` as the edge label denotes the wildcard. -/
noncomputable def maxlen {α : Type*} [DecidableEq α] (K : ℕ) (sentinel : α)
    (rows : List (List α)) (choose : Finset (List α) → Option (List α))
    (v : List α) (a : Option α) : Option (List α) := by
  classical
  exact choose ((longer K rows v K).filter fun u =>
    match a with
    | none => True
    | some b => HasOutEdge K sentinel rows u b)

/-- Co-lexicographic source order, with final-symbol tie breaking. -/
def RowLE {α : Type*} [LinearOrder α] (w z : List α) : Prop :=
  w.dropLast.reverse < z.dropLast.reverse ∨
    (w.dropLast = z.dropLast ∧ w ≤ z)

/-- A start dummy belongs to a complete sentinel-prefix chain ending at an ordinary source. -/
def IsStartDummy {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) (w : List α) : Prop :=
  ∃ s : List α, s.length = K ∧ sentinel ∉ s ∧
    (∃ z ∈ rows, z.dropLast = s) ∧
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
      w = List.replicate (K + 1 - j) sentinel ++ s.take j) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ K →
      List.replicate (K + 1 - j) sentinel ++ s.take j ∈ rows

/-- Ordinary sources have incoming support and sentinel-free targets have outgoing support.
Rows containing the sentinel are complete start-chain dummies or terminal dummies. -/
def SentinelPadding {α : Type*} (K : ℕ) (sentinel : α)
    (rows : List (List α)) : Prop :=
  (∀ w ∈ rows, sentinel ∉ w.dropLast → ∃ z ∈ rows, z.tail = w.dropLast) ∧
    (∀ w ∈ rows, sentinel ∉ w.tail → ∃ z ∈ rows, z.dropLast = w.tail) ∧
    (∀ w ∈ rows, sentinel ∈ w →
      IsStartDummy K sentinel rows w ∨
        (sentinel ∉ w.dropLast ∧ w.getLast? = some sentinel))

/-- A terminal dummy is the only row of its maximum-order source node. -/
def TerminalUnique {α : Type*} (sentinel : α) (rows : List (List α)) : Prop :=
  ∀ w ∈ rows, w.getLast? = some sentinel →
    ∀ z ∈ rows, z.dropLast = w.dropLast → z = w

/-- The nonempty block of rows $[i, j)$ (half-open indices) holding exactly the rows with the given
suffix label. -/
def IsNodeInterval {α : Type*} (rows : List (List α)) (v : List α)
    (i j : ℕ) : Prop :=
  i < j ∧ j ≤ rows.length ∧ ∀ r : Fin rows.length,
    shorter (rows.get r).dropLast v.length = v ↔ i ≤ r.val ∧ r.val < j

/-! ### Fixed-length rows and their suffixes -/

private theorem row_ne_nil {α : Type*} {K : ℕ} {w : List α} (h : w.length = K + 1) :
    w ≠ [] := by
  intro he
  simp [he] at h

private theorem row_last {α : Type*} (sentinel : α) {w : List α} (hn : w ≠ []) :
    w.getLast? = some (w.getLastD sentinel) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
  rfl

private theorem row_split {α : Type*} (sentinel : α) {w : List α} (hn : w ≠ []) :
    w.dropLast ++ [w.getLastD sentinel] = w := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
  exact List.dropLast_append_getLast hn

private theorem suffix_iff_shorter {α : Type*} {u v : List α} :
    u <:+ v ↔ shorter v u.length = u := by
  rw [shorter, List.rtake]
  exact List.suffix_iff_eq_drop.trans eq_comm

private theorem length_shorter {α : Type*} (v : List α) (k : ℕ) :
    (shorter v k).length = min k v.length := by
  simp only [shorter, List.rtake, List.length_drop]
  omega

private theorem shorter_self {α : Type*} (v : List α) : shorter v v.length = v := by
  simp [shorter, List.rtake]

private theorem shorter_tail {α : Type*} {w : List α} {k : ℕ}
    (hk : k ≤ w.length - 1) : shorter w.tail k = shorter w k := by
  cases w with
  | nil => simp [shorter]
  | cons a w =>
    simp only [shorter, List.rtake, List.tail_cons, List.length_cons] at hk ⊢
    have : w.length + 1 - k = w.length - k + 1 := by omega
    rw [this, List.drop_succ_cons]

private theorem rowEdges_eq_map {α : Type*} {K : ℕ} {rows : List (List α)}
    (hlength : ∀ w ∈ rows, w.length = K + 1) :
    rowEdges K rows = rows.map fun w => (kmerEdge w, w.getLast?) := by
  induction rows with
  | nil => rfl
  | cons w rows ih =>
    have hw := hlength w (List.mem_cons_self ..)
    have ht : ∀ z ∈ rows, z.length = K + 1 := fun z hz =>
      hlength z (List.mem_cons_of_mem _ hz)
    rw [rowEdges, List.flatMap_cons, deBruijnEdges, kmers_exact _ _ hw]
    change (kmerEdge w, w.getLast?) :: rowEdges K rows = _
    rw [ih ht]
    rfl

private theorem mem_nodes {α : Type*} [DecidableEq α] {K k : ℕ} {rows : List (List α)}
    (hlength : ∀ w ∈ rows, w.length = K + 1) {u : List α} :
    u ∈ nodes K rows k ↔ ∃ w ∈ rows, shorter w.dropLast k = u := by
  simp [nodes, rowEdges_eq_map hlength, Function.comp_def, kmerEdge]

private theorem mem_padded_longer {α : Type*} [DecidableEq α] {K k : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) {u v : List α} :
    v ∈ longer K rows u k ↔ (∃ w ∈ rows, shorter w.dropLast k = v) ∧ u <:+ v := by
  rw [longer, Finset.mem_filter, mem_nodes hlength]

private theorem hasOutEdge_iff {α : Type*} {K : ℕ} {rows : List (List α)}
    (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel a : α} {u : List α} :
    HasOutEdge K sentinel rows u a ↔ a ≠ sentinel ∧
      ∃ w ∈ rows, shorter w.dropLast u.length = u ∧ w.getLast? = some a := by
  simp only [HasOutEdge, rowEdges_eq_map hlength, List.mem_map, kmerEdge]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hs, ha⟩
    exact ⟨w, hw, hs, ha⟩
  · rintro ⟨w, hw, hs, ha⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hs, ha⟩

private theorem mem_padded_backward {α : Type*} [DecidableEq α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel : α}
    {u y : List α} : y ∈ backward K sentinel rows u ↔ ∃ w ∈ rows,
      w.getLast? ≠ some sentinel ∧ shorter w.tail u.length = u ∧
      shorter w.dropLast u.length = y := by
  simp only [backward, rowEdges_eq_map hlength, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq, kmerEdge]
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hn, hu⟩, hy⟩
    exact ⟨w, hw, hn, hu, hy⟩
  · rintro ⟨w, hw, hn, hu, hy⟩
    exact ⟨_, ⟨⟨w, hw, rfl⟩, hn, hu⟩, hy⟩

/-! ### What the two kinds of padding supply -/

private theorem start_prefix_ne_nil {α : Type*} {s : List α} {j : ℕ}
    (hj : 0 < j) (hjs : j ≤ s.length) : s.take j ≠ [] := by
  rw [← List.length_pos_iff, List.length_take, Nat.min_eq_left hjs]
  exact hj

private theorem start_word_source {α : Type*} (sentinel : α) {s : List α} {K j : ℕ}
    (hj : 0 < j) (hjs : j ≤ s.length) :
    (List.replicate (K + 1 - j) sentinel ++ s.take j).dropLast =
      List.replicate (K + 1 - j) sentinel ++ s.take (j - 1) := by
  rw [List.dropLast_append_of_ne_nil (start_prefix_ne_nil hj hjs)]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_sub_one, List.take_succ_eq_append_getElem (by omega), List.dropLast_concat]

private theorem start_word_target {α : Type*} (sentinel : α) (s : List α) {K j : ℕ}
    (hj : j ≤ K) :
    (List.replicate (K + 1 - j) sentinel ++ s.take j).tail =
      List.replicate (K - j) sentinel ++ s.take j := by
  have h : K + 1 - j = (K - j) + 1 := by omega
  rw [h, List.replicate_succ, List.cons_append, List.tail_cons]

/-- If `rows` satisfy `SentinelPadding K sentinel rows` and `w ∈ rows` has
`w.getLast? ≠ some sentinel`, some row's source is `w.tail`.

Source: derived here from the start and terminal padding in C. Boucher, A. Bowe, T. Gagie,
S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, DCC 2015, 383–392,
https://doi.org/10.1109/DCC.2015.70; arXiv:1411.2718v2, Section 3. -/
theorem SentinelPadding.target {α : Type*} {K : ℕ} {rows : List (List α)} {sentinel : α}
    (hpadding : SentinelPadding K sentinel rows) {w : List α} (hw : w ∈ rows)
    (ha : w.getLast? ≠ some sentinel) : ∃ z ∈ rows, z.dropLast = w.tail := by
  by_cases h : sentinel ∈ w
  · rcases hpadding.2.2 w hw h with hd | ⟨_, hs⟩
    · obtain ⟨s, hsl, _, ⟨z, hz, hzs⟩, ⟨j, hj, hjK, rfl⟩, hchain⟩ := hd
      rw [start_word_target _ _ hjK]
      by_cases hj' : j = K
      · subst j
        refine ⟨z, hz, ?_⟩
        simpa only [Nat.sub_self, List.replicate_zero, List.nil_append,
          List.take_of_length_le hsl.le] using hzs
      · refine ⟨_, hchain (j + 1) (by omega) (by omega), ?_⟩
        rw [start_word_source sentinel (by omega) (by omega)]
        congr 2
        omega
    · exact (ha hs).elim
  · exact hpadding.2.1 w hw (fun hm => h (List.tail_subset w hm))

/-- In a padded matrix, each represented maximum-order node ending in an ordinary character has
an ordinary incoming row. An ordinary source has one by padding; an intermediate start source
has the preceding dummy in its chain. The all-sentinel start source is deliberately excluded.

Source: derived here from the incoming support and start padding in C. Boucher, A. Bowe,
T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, DCC 2015, 383–392,
https://doi.org/10.1109/DCC.2015.70; arXiv:1411.2718v2, Section 3. -/
theorem SentinelPadding.source {α : Type*} {K : ℕ} {rows : List (List α)} {sentinel : α}
    (hpadding : SentinelPadding K sentinel rows) {w : List α} (hw : w ∈ rows)
    {a : α} (ha : a ≠ sentinel) (hlast : w.dropLast.getLast? = some a) :
    ∃ z ∈ rows, z.tail = w.dropLast ∧ z.getLast? = some a := by
  have hex : ∃ z ∈ rows, z.tail = w.dropLast := by
    by_cases hwS : sentinel ∈ w.dropLast
    · rcases hpadding.2.2 w hw (List.dropLast_subset w hwS) with hd | ⟨hn, _⟩
      · obtain ⟨s, hsl, _, _, ⟨j, hj, hjK, rfl⟩, hchain⟩ := hd
        rw [start_word_source sentinel (by omega) (by omega)] at hlast ⊢
        have h1 : 1 < j := by
          by_contra! hj1
          have : j = 1 := by omega
          subst j
          rw [Nat.add_sub_cancel, Nat.sub_self, List.take_zero, List.append_nil] at hlast
          rw [List.getLast?_replicate, ite_eq_right (by omega : K ≠ 0)] at hlast
          exact ha (Option.some.inj hlast.symm)
        refine ⟨_, hchain (j - 1) (by omega) (by omega), ?_⟩
        rw [start_word_target _ _ (by omega)]
        congr 2
        omega
      · exact (hn hwS).elim
    · exact hpadding.1 w hw hwS
  obtain ⟨z, hz, hz'⟩ := hex
  refine ⟨z, hz, hz', ?_⟩
  have ht : z.tail ≠ [] := by
    intro he
    rw [← hz', he] at hlast
    simp at hlast
  cases z with
  | nil => exact (ht rfl).elim
  | cons b z =>
    change z ≠ [] at ht
    change z = w.dropLast at hz'
    rw [List.getLast?_cons_of_ne_nil ht, hz', hlast]

/-! ### Relating padded rows to the existing BOSS matrix -/

private def rowMatrix {α : Type*} (sentinel : α) (rows : List (List α)) :
    List (List α × α) :=
  rows.map fun w => (w.dropLast, w.getLastD sentinel)

private theorem source_length {α : Type*} {K : ℕ} {w : List α}
    (h : w.length = K + 1) : w.dropLast.length = K := by
  simp [List.length_dropLast, h]

private theorem source_at_max {α : Type*} {K : ℕ} {w : List α}
    (h : w.length = K + 1) : shorter w.dropLast K = w.dropLast := by
  nth_rw 1 [← source_length h]
  exact shorter_self _

open Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn
  (IsBOSSMatrix RowLT IsNode HasEdge HasTargets HasSources IsMaxlen IsMaxlenFn firstMaxlen
    isMaxlenFn_firstMaxlen exists_interval_of_isNode forward_eq_bind_maxlen
    lastchar_eq_bind_maxlen backward_eq_image_maxlen)

private theorem isBOSSMatrix_rowMatrix {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (sentinel : α)
    (hlength : ∀ w ∈ rows, w.length = K + 1) (hnd : rows.Nodup)
    (hsorted : rows.Pairwise RowLE) : IsBOSSMatrix K (rowMatrix sentinel rows) := by
  constructor
  · intro r hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact source_length (hlength w hw)
  · rw [rowMatrix, List.pairwise_map]
    refine (hsorted.and hnd).imp_of_mem ?_
    intro w z hw hz h
    rcases h with ⟨h | ⟨he, hle⟩, hne⟩
    · exact Or.inl h
    · refine Or.inr ⟨he, ?_⟩
      have hlt : w < z := lt_of_le_of_ne hle hne
      have hw' := row_split sentinel (row_ne_nil (hlength w hw))
      have hz' := row_split sentinel (row_ne_nil (hlength z hz))
      rw [← hw', ← hz', he, List.append_left_lt_iff] at hlt
      exact (List.lex_singleton_iff _ _).mp ((List.lt_iff_lex_lt _ _).mp hlt)

private theorem isNode_of_mem_nodes {α : Type*} [LinearOrder α] {K k : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    {u : List α} (hu : u ∈ nodes K rows k) (sentinel : α) :
    IsNode (rowMatrix sentinel rows) u := by
  obtain ⟨w, hw, rfl⟩ := (mem_nodes hlength).mp hu
  exact ⟨(w.dropLast, w.getLastD sentinel), List.mem_map.mpr ⟨w, hw, rfl⟩,
    List.drop_suffix _ _⟩

private theorem length_of_mem_nodes {α : Type*} [DecidableEq α] {K k : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) (hk : k ≤ K)
    {u : List α} (hu : u ∈ nodes K rows k) : u.length = k := by
  obtain ⟨w, hw, rfl⟩ := (mem_nodes hlength).mp hu
  rw [length_shorter, source_length (hlength w hw), Nat.min_eq_left hk]

private theorem padded_longer_eq {α : Type*} [LinearOrder α] {K k : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    (sentinel : α) (u : List α) :
    longer K rows u k = Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.longer
      (rowMatrix sentinel rows) u k := by
  ext β
  rw [mem_padded_longer hlength]
  simp [Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.longer, rowMatrix, shorter,
    Function.comp_def]

private theorem hasTargets_rowMatrix {α : Type*} [LinearOrder α] {K : ℕ} {rows : List (List α)}
    (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel a : α}
    (hpadding : SentinelPadding K sentinel rows) (ha : a ≠ sentinel) :
    HasTargets (rowMatrix sentinel rows) a := by
  intro r hr hra
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  change w.getLastD sentinel = a at hra
  have hwne := row_ne_nil (hlength w hw)
  obtain ⟨z, hz, hzt⟩ := hpadding.target hw (by rw [row_last sentinel hwne, hra]; simpa)
  refine ⟨(z.dropLast, z.getLastD sentinel), List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
  change z.dropLast = (w.dropLast ++ [a]).drop 1
  rw [← hra, row_split sentinel hwne, hzt, List.drop_one]

private theorem hasSources_rowMatrix {α : Type*} [LinearOrder α] {K : ℕ} {rows : List (List α)}
    (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel a : α} {u : List α}
    (hpadding : SentinelPadding K sentinel rows) (ha : a ≠ sentinel)
    (hu : u.getLast? = some a) : HasSources (rowMatrix sentinel rows) u := by
  intro r hr hur
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  change u <:+ w.dropLast at hur
  obtain ⟨p, hp⟩ := hur
  have hlast : w.dropLast.getLast? = some a := by
    rw [← hp, List.getLast?_append, hu]
    rfl
  obtain ⟨z, hz, hzt, _⟩ := hpadding.source hw ha hlast
  refine ⟨(z.dropLast, z.getLastD sentinel), List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
  change (z.dropLast ++ [z.getLastD sentinel]).drop 1 = w.dropLast
  rw [row_split sentinel (row_ne_nil (hlength z hz)), List.drop_one, hzt]

private theorem padded_hasEdge_eq {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    {sentinel a : α} (ha : a ≠ sentinel) (u : List α) :
    HasOutEdge K sentinel rows u a ↔ HasEdge (rowMatrix sentinel rows) u a := by
  rw [hasOutEdge_iff hlength, and_iff_right ha]
  constructor
  · rintro ⟨w, hw, hwu, hwa⟩
    have hlast := row_last sentinel (row_ne_nil (hlength w hw))
    exact ⟨(w.dropLast, w.getLastD sentinel), List.mem_map.mpr ⟨w, hw, rfl⟩,
      suffix_iff_shorter.mpr hwu, Option.some.inj (hlast.symm.trans hwa)⟩
  · rintro ⟨r, hr, hru, hra⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact ⟨w, hw, suffix_iff_shorter.mp hru,
      (row_last sentinel (row_ne_nil (hlength w hw))).trans (congrArg some hra)⟩

private theorem padded_forward_eq {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel a : α}
    (hpadding : SentinelPadding K sentinel rows) (ha : a ≠ sentinel)
    {u : List α} (hk : u.length ≤ K) :
    forward K sentinel rows u a = Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.forward
      (rowMatrix sentinel rows) u a := by
  classical
  have hm := (padded_hasEdge_eq hlength ha u)
  unfold forward Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.forward
  split_ifs with he hc h
  · rfl
  · exfalso
    apply hc
    refine ⟨hm.mp he, ?_⟩
    obtain ⟨r, hr, hu, hwa⟩ := hm.mp he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    change u <:+ w.dropLast at hu
    change w.getLastD sentinel = a at hwa
    have hwne := row_ne_nil (hlength w hw)
    have hwlast : w.getLast? ≠ some sentinel := by
      rw [row_last sentinel hwne, hwa]
      simpa using ha
    obtain ⟨z, hz, hzt⟩ := hpadding.target hw hwlast
    refine ⟨(z.dropLast, z.getLastD sentinel), List.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
    change (u ++ [a]).rtake u.length <:+ z.dropLast
    obtain ⟨t, ht⟩ := hu
    have hcut : shorter (u ++ [a]) u.length = shorter w u.length := by
      rw [← row_split sentinel hwne, ← ht, hwa, List.append_assoc]
      unfold shorter List.rtake
      have hl : (t ++ (u ++ [a])).length - u.length =
          t.length + ((u ++ [a]).length - u.length) := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hl, ← List.drop_drop, List.drop_left]
    rw [hzt]
    change shorter (u ++ [a]) u.length <:+ w.tail
    have hcutLen : u.length ≤ w.length - 1 := by
      rw [hlength w hw]
      omega
    rw [hcut, ← shorter_tail hcutLen]
    exact List.drop_suffix _ _
  · exact (he (hm.mpr h.1)).elim
  · rfl

private theorem padded_edges_bound {α : Type*} [LinearOrder α] [Fintype α]
    {σ K : ℕ} {rows : List (List α)} {sentinel : α}
    (hlength : ∀ w ∈ rows, w.length = K + 1) (hnd : rows.Nodup)
    (hterminal : TerminalUnique sentinel rows)
    (hc : Fintype.card α = σ + 1) (hpos : 0 < σ) (hs : ∀ a : α, sentinel ≤ a) :
    rows.length ≤ σ * (nodes K rows K).card := by
  let ordinary := (Finset.univ : Finset α).erase sentinel
  have hcard : ordinary.card = σ := by
    simp [ordinary, Finset.card_erase_of_mem, hc]
  obtain ⟨a₀, ha₀⟩ : ordinary.Nonempty := Finset.card_pos.mp (hcard ▸ hpos)
  let f (w : List α) : List α × α :=
    (w.dropLast, if w.getLast? = some sentinel then a₀ else w.getLastD sentinel)
  rw [← List.toFinset_card_of_nodup hnd, mul_comm, ← hcard, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro w hw
    have hw' := List.mem_toFinset.mp (Finset.mem_coe.mp hw)
    apply Finset.mem_coe.mpr
    rw [Finset.mem_product]
    refine ⟨(mem_nodes hlength).mpr ⟨w, hw', source_at_max (hlength w hw')⟩, ?_⟩
    by_cases h : w.getLast? = some sentinel
    · simpa [f, h] using ha₀
    · have hlast := row_last sentinel (row_ne_nil (hlength w hw'))
      have hne : w.getLastD sentinel ≠ sentinel := fun e => h (hlast.trans (congrArg some e))
      have hab : sentinel < w.getLastD sentinel := lt_of_le_of_ne (hs _) hne.symm
      change (if w.getLast? = some sentinel then a₀ else w.getLastD sentinel) ∈ ordinary
      rw [ite_eq_right h]
      exact Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩
  · intro w hw z hz he
    have hw' := List.mem_toFinset.mp (Finset.mem_coe.mp hw)
    have hz' := List.mem_toFinset.mp (Finset.mem_coe.mp hz)
    have hs : w.dropLast = z.dropLast := congrArg Prod.fst he
    by_cases ht : w.getLast? = some sentinel
    · exact (hterminal w hw' ht z hz' hs.symm).symm
    by_cases htz : z.getLast? = some sentinel
    · exact hterminal z hz' htz w hw' hs
    have hl : w.getLastD sentinel = z.getLastD sentinel := by
      simpa [f, ht, htz] using congrArg Prod.snd he
    rw [← row_split sentinel (row_ne_nil (hlength w hw')),
      ← row_split sentinel (row_ne_nil (hlength z hz')), hs, hl]

private theorem padded_interval {α : Type*} [LinearOrder α] {K k : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) {sentinel : α}
    (hM : IsBOSSMatrix K (rowMatrix sentinel rows)) {v : List α}
    (hv : v ∈ nodes K rows k) : ∃ i j, IsNodeInterval rows v i j := by
  obtain ⟨i, j, hij, hj, hi⟩ := exists_interval_of_isNode hM.sorted
    (isNode_of_mem_nodes hlength hv sentinel)
  have hj' : j < rows.length := by simpa [rowMatrix] using hj
  refine ⟨i, j + 1, by omega, by omega, fun r => ?_⟩
  rw [← suffix_iff_shorter]
  have hr : r.val < (rowMatrix sentinel rows).length := by simp [rowMatrix]
  have hh := hi r.val hr
  simp only [rowMatrix, List.getElem_map, Nat.lt_succ_iff] at hh ⊢
  exact hh

private noncomputable def maxlenCandidates {α : Type*} [DecidableEq α] (K : ℕ) (sentinel : α)
    (rows : List (List α)) (u : List α) (c : Option α) : Finset (List α) := by
  classical
  exact (longer K rows u K).filter fun v => match c with
    | none => True
    | some a => HasOutEdge K sentinel rows v a

private theorem mem_maxlenCandidates {α : Type*} [DecidableEq α] {K : ℕ} {rows : List (List α)}
    {sentinel : α} {u β : List α} {c : Option α} :
    β ∈ maxlenCandidates K sentinel rows u c ↔
      β ∈ longer K rows u K ∧ match c with
        | none => True
        | some a => HasOutEdge K sentinel rows β a := by
  classical
  exact Finset.mem_filter

private theorem isMaxlen_iff_mem_candidates {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    {sentinel : α} {u β : List α} {c : Option α} (hc : c ≠ some sentinel) :
    IsMaxlen (rowMatrix sentinel rows) u c β ↔ β ∈ maxlenCandidates K sentinel rows u c := by
  classical
  rw [mem_maxlenCandidates, mem_padded_longer hlength]
  have hb : (∃ r ∈ rowMatrix sentinel rows, r.1 = β) ↔
      ∃ w ∈ rows, shorter w.dropLast K = β := by
    simp only [rowMatrix, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, (source_at_max (hlength w hw)).trans h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨_, ⟨w, hw, rfl⟩, (source_at_max (hlength w hw)).symm.trans h⟩
  cases c with
  | none =>
    constructor
    · rintro ⟨hs, r, hr, hrβ, _⟩
      exact ⟨⟨hb.mp ⟨r, hr, hrβ⟩, hs⟩, trivial⟩
    · rintro ⟨⟨hm, hs⟩, _⟩
      obtain ⟨r, hr, hrβ⟩ := hb.mpr hm
      exact ⟨hs, r, hr, hrβ, fun a ha => (Option.not_mem_none a ha).elim⟩
  | some a =>
    have ha : a ≠ sentinel := fun h => hc (congrArg some h)
    change IsMaxlen (rowMatrix sentinel rows) u (some a) β ↔
      ((∃ w ∈ rows, shorter w.dropLast K = β) ∧ u <:+ β) ∧ HasOutEdge K sentinel rows β a
    rw [padded_hasEdge_eq hlength ha]
    simp only [IsMaxlen, Option.mem_some_iff]
    constructor
    · rintro ⟨hs, r, hr, hrβ, hra⟩
      refine ⟨⟨hb.mp ⟨r, hr, hrβ⟩, hs⟩, r, hr, ?_, hra a rfl⟩
      exact hrβ ▸ List.suffix_refl _
    · rintro ⟨⟨hβ, hs⟩, r, hr, hsr, hra⟩
      refine ⟨hs, r, hr, ?_, fun b h => ?_⟩
      · have hrlen : r.1.length = K := by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
          exact source_length (hlength w hw)
        obtain ⟨w, hw, h⟩ := hβ
        have hbl : β.length = K := by
          rw [← h, source_at_max (hlength w hw), source_length (hlength w hw)]
        exact (hsr.eq_of_length (hbl.trans hrlen.symm)).symm
      · exact h ▸ hra

private noncomputable def compatibleMaxlen {α : Type*} [LinearOrder α] (K : ℕ)
    (sentinel : α) (rows : List (List α)) (choose : Finset (List α) → Option (List α))
    (u : List α) (c : Option α) : Option (List α) :=
  if c = some sentinel then firstMaxlen (rowMatrix sentinel rows) u c
  else maxlen K sentinel rows choose u c

private theorem compatibleMaxlen_spec {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1) (sentinel : α)
    {choose : Finset (List α) → Option (List α)}
    (hchoose : ∀ s : Finset (List α),
      (choose s = none ↔ s = ∅) ∧ ∀ u, choose s = some u → u ∈ s) :
    IsMaxlenFn (rowMatrix sentinel rows) (compatibleMaxlen K sentinel rows choose) := by
  classical
  intro u c
  by_cases hc : c = some sentinel
  · simpa [compatibleMaxlen, hc] using isMaxlenFn_firstMaxlen (rowMatrix sentinel rows) u c
  · rw [compatibleMaxlen, ite_eq_right hc]
    classical
    let s := maxlenCandidates K sentinel rows u c
    change (∀ β ∈ choose s, IsMaxlen (rowMatrix sentinel rows) u c β) ∧
      (choose s = none → ∀ β, ¬ IsMaxlen (rowMatrix sentinel rows) u c β)
    constructor
    · intro β hβ
      exact (isMaxlen_iff_mem_candidates hlength hc).mpr ((hchoose s).2 β (Option.mem_def.mp hβ))
    · intro hn β hβ
      have hm : β ∈ s := (isMaxlen_iff_mem_candidates hlength hc).mp hβ
      rw [(hchoose s).1.mp hn] at hm
      exact Finset.notMem_empty _ hm

private theorem last_of_suffix {α : Type*} {u v : List α} {a : α}
    (hs : u <:+ v) (ha : u.getLast? = some a) : v.getLast? = some a := by
  obtain ⟨p, hp⟩ := hs
  rw [← hp, List.getLast?_append, ha]
  rfl

private theorem padded_backward_eq_of_ordinary {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    {sentinel a : α} {u : List α} (hk : u.length ≤ K) (ha : a ≠ sentinel)
    (hu : u.getLast? = some a) :
    backward K sentinel rows u = Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.backward
      (rowMatrix sentinel rows) u := by
  ext y
  rw [mem_padded_backward hlength]
  simp only [Cslib.Bioinformatics.Assembly.VariableOrderDeBruijn.backward, rowMatrix,
    List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, _, hv, hy⟩
    refine ⟨_, ⟨⟨w, hw, rfl⟩, ?_⟩, hy⟩
    change shorter (w.dropLast ++ [w.getLastD sentinel]) u.length = u
    rw [row_split sentinel (row_ne_nil (hlength w hw)),
      ← shorter_tail (by rw [hlength w hw]; omega)]
    exact hv
  · rintro ⟨r, ⟨hr, hv⟩, hy⟩
    obtain ⟨w, hw, rfl⟩ := hr
    change shorter (w.dropLast ++ [w.getLastD sentinel]) u.length = u at hv
    rw [row_split sentinel (row_ne_nil (hlength w hw)),
      ← shorter_tail (by rw [hlength w hw]; omega)] at hv
    have hs : u <:+ w := (suffix_iff_shorter.mpr hv).trans
      (by simpa only [List.drop_one] using List.drop_suffix 1 w)
    refine ⟨w, hw, ?_, hv, hy⟩
    rw [last_of_suffix hs hu]
    simpa using ha

private theorem padded_backward_empty_of_sentinel {α : Type*} [DecidableEq α] {K : ℕ}
    {rows : List (List α)} (hlength : ∀ w ∈ rows, w.length = K + 1)
    {sentinel : α} {u : List α} (hu : u.getLast? = some sentinel) :
    backward K sentinel rows u = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  obtain ⟨w, _, hlast, hcut, _⟩ := (mem_padded_backward hlength).mp hy
  have hs : u <:+ w := (suffix_iff_shorter.mpr hcut).trans
    (by simpa only [List.drop_one] using List.drop_suffix 1 w)
  exact hlast (last_of_suffix hs hu)

private theorem wildcard_isMaxlen {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} {sentinel : α} {choose : Finset (List α) → Option (List α)}
    (hmx : IsMaxlenFn (rowMatrix sentinel rows) (compatibleMaxlen K sentinel rows choose))
    {v β : List α} (h : maxlen K sentinel rows choose v none = some β) :
    IsMaxlen (rowMatrix sentinel rows) v none β := by
  apply (hmx v none).1
  simpa [compatibleMaxlen, Option.mem_def] using h

private theorem wildcard_some_of_isMaxlen {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} {sentinel : α} {choose : Finset (List α) → Option (List α)}
    (hmx : IsMaxlenFn (rowMatrix sentinel rows) (compatibleMaxlen K sentinel rows choose))
    {v β : List α} (h : IsMaxlen (rowMatrix sentinel rows) v none β) :
    ∃ β', maxlen K sentinel rows choose v none = some β' := by
  cases h' : maxlen K sentinel rows choose v none with
  | none => exact ((hmx v none).2 (by simpa [compatibleMaxlen] using h') β h).elim
  | some β' => exact ⟨β', rfl⟩

private theorem length_of_isMaxlen {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} {sentinel : α} (hM : IsBOSSMatrix K (rowMatrix sentinel rows))
    {v β : List α} {c : Option α} (h : IsMaxlen (rowMatrix sentinel rows) v c β) :
    β.length = K := by
  obtain ⟨_, r, hr, rfl, _⟩ := h
  exact hM.length_label r hr

private noncomputable def backwardViaLift {α : Type*} [DecidableEq α] (K k : ℕ) (sentinel : α)
    (rows : List (List α)) (choose : Finset (List α) → Option (List α)) (u : List α) :
    Finset (List α) :=
  (longer K rows u (k + 1)).biUnion fun v =>
    match maxlen K sentinel rows choose v none with
    | none => ∅
    | some β => (backward K sentinel rows β).image fun p => shorter p k

private theorem mem_backwardViaLift {α : Type*} [DecidableEq α] {K k : ℕ} {sentinel : α}
    {rows : List (List α)} {choose : Finset (List α) → Option (List α)} {u y : List α} :
    y ∈ backwardViaLift K k sentinel rows choose u ↔
      ∃ v ∈ longer K rows u (k + 1), ∃ β, maxlen K sentinel rows choose v none = some β ∧
        ∃ p ∈ backward K sentinel rows β, shorter p k = y := by
  simp only [backwardViaLift, Finset.mem_biUnion]
  apply exists_congr
  intro v
  cases h : maxlen K sentinel rows choose v none <;> simp [Finset.mem_image]

private theorem padded_backward_order_zero {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} {sentinel : α} (hlength : ∀ w ∈ rows, w.length = K + 1)
    (hpadding : SentinelPadding K sentinel rows) (hK : 0 < K)
    (hM : IsBOSSMatrix K (rowMatrix sentinel rows))
    {choose : Finset (List α) → Option (List α)}
    (hmx : IsMaxlenFn (rowMatrix sentinel rows) (compatibleMaxlen K sentinel rows choose)) :
    backward K sentinel rows [] = backwardViaLift K 0 sentinel rows choose [] := by
  ext y
  rw [mem_padded_backward hlength, mem_backwardViaLift]
  constructor
  · rintro ⟨w, hw, ho, _, hy⟩
    have hwne := row_ne_nil (hlength w hw)
    let a := w.getLastD sentinel
    have hwa : w.getLast? = some a := row_last sentinel hwne
    have ha : a ≠ sentinel := fun h => ho (hwa.trans (congrArg some h))
    obtain ⟨z, hz, hz'⟩ := hpadding.target hw ho
    have hlast : z.dropLast.getLast? = some a := by
      rw [hz', List.getLast?_tail, hlength w hw, ite_eq_right (by omega), hwa]
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hlast
    have hvs : [a] <:+ z.dropLast := ⟨p, hp.symm⟩
    have hvl : [a] ∈ longer K rows [] (0 + 1) :=
      (mem_padded_longer hlength).mpr
        ⟨⟨z, hz, suffix_iff_shorter.mp hvs⟩, List.nil_suffix⟩
    have hm : IsMaxlen (rowMatrix sentinel rows) [a] none z.dropLast := by
      exact ⟨hvs, (z.dropLast, z.getLastD sentinel), List.mem_map.mpr ⟨z, hz, rfl⟩, rfl,
        fun _ h => (Option.not_mem_none _ h).elim⟩
    obtain ⟨β, hβ⟩ := wildcard_some_of_isMaxlen hmx hm
    have hmβ := wildcard_isMaxlen hmx hβ
    have hbl := length_of_isMaxlen hM hmβ
    obtain ⟨hbs, r, hr, hrv, _⟩ := hmβ
    obtain ⟨z', hzM, rfl⟩ := List.mem_map.mp hr
    change z'.dropLast = β at hrv
    have hl : z'.dropLast.getLast? = some a := by
      rw [hrv]
      exact last_of_suffix hbs (by simp)
    obtain ⟨t, htM, htv, hta⟩ := hpadding.source hzM ha hl
    have htl : t.dropLast.length = K := source_length (hlength t htM)
    have hmem : t.dropLast ∈ backward K sentinel rows β := by
      refine (mem_padded_backward hlength).mpr ⟨t, htM, ?_, ?_, ?_⟩
      · rw [hta]
        simpa using ha
      · rw [htv, hrv, shorter_self]
      · rw [hbl, ← htl, shorter_self]
    exact ⟨[a], hvl, β, hβ, t.dropLast, hmem, by simpa [shorter] using hy⟩
  · rintro ⟨v, _, β, _, p, hp, hy⟩
    obtain ⟨w, hw, ho, _, _⟩ := (mem_padded_backward hlength).mp hp
    exact ⟨w, hw, ho, by simp [shorter], by simpa [shorter] using hy⟩

private theorem padded_backward_reduction {α : Type*} [LinearOrder α] {K : ℕ}
    {rows : List (List α)} {sentinel : α} (hlength : ∀ w ∈ rows, w.length = K + 1)
    (hpadding : SentinelPadding K sentinel rows) (hM : IsBOSSMatrix K (rowMatrix sentinel rows))
    {choose : Finset (List α) → Option (List α)}
    (hmx : IsMaxlenFn (rowMatrix sentinel rows) (compatibleMaxlen K sentinel rows choose))
    {u : List α} (hk : u.length < K) :
    backward K sentinel rows u = backwardViaLift K u.length sentinel rows choose u := by
  classical
  cases hlast : u.getLast? with
  | none =>
    have he := List.getLast?_eq_none_iff.mp hlast
    subst u
    exact padded_backward_order_zero hlength hpadding hk hM hmx
  | some a =>
    by_cases ha : a = sentinel
    · subst a
      rw [padded_backward_empty_of_sentinel hlength hlast, eq_comm]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      obtain ⟨v, hv, β, hβ, p, hp, _⟩ := mem_backwardViaLift.mp hy
      have hvs := ((mem_padded_longer hlength).mp hv).2
      have hbs := (wildcard_isMaxlen hmx hβ).1
      have hb := last_of_suffix (hvs.trans hbs) hlast
      rw [padded_backward_empty_of_sentinel hlength hb] at hp
      exact Finset.notMem_empty _ hp
    · have hne : u ≠ [] := by
        intro he
        simp [he] at hlast
      have ha' : u.getLast hne = a :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      rw [padded_backward_eq_of_ordinary hlength hk.le ha hlast,
        backward_eq_image_maxlen hM hne hk (ha' ▸ hasTargets_rowMatrix hlength hpadding ha)
          (hasSources_rowMatrix hlength hpadding ha hlast) hmx,
        Finset.biUnion_image]
      unfold backwardViaLift
      apply Finset.biUnion_congr (padded_longer_eq hlength sentinel u).symm
      intro w hw
      have hw' : w ∈ longer K rows u (u.length + 1) :=
        (padded_longer_eq hlength sentinel u) ▸ hw
      have hwu := ((mem_padded_longer hlength).mp hw').2
      cases hβ : maxlen K sentinel rows choose w none with
      | none => simp [compatibleMaxlen, hβ]
      | some β =>
        have hspec := wildcard_isMaxlen hmx hβ
        have hlen := length_of_isMaxlen hM hspec
        have hl := last_of_suffix (hwu.trans hspec.1) hlast
        simp only [compatibleMaxlen, reduceCtorEq, ite_false, hβ, Option.map_some,
          Option.getD_some]
        rw [padded_backward_eq_of_ordinary hlength hlen.le ha hl]

/-! ### The full padded reduction -/

/-- Variable-order navigation in a padded BOSS de Bruijn matrix reduces to maximum-order
navigation and suffix truncation. All orders share maximal intervals of the same rows, and
`n` maximum-order nodes occupy at most `σ * n` rows. Here `σ` counts ordinary symbols only;
the alphabet additionally contains its least sentinel. The ordinary alphabet is nonempty:
a singleton terminal node would otherwise violate the row bound when `σ = 0`.

Rows are distinct length-`K + 1` words, sorted co-lexicographically by their sources with
final-symbol ties. `SentinelPadding` records incoming support for ordinary sources, outgoing
support for sentinel-free targets, and complete start-dummy chains anchored at represented
ordinary sources. Those chains supply incoming support to their intermediate sources and
connect their targets to the next source; the all-sentinel start source needs no incoming
row. Terminal dummies are singleton source blocks and need no row starting at their target.
Their sentinel labels never represent edges, but their rows remain in intervals and counts.

`choose` selects any member of a nonempty candidate set and returns `none` exactly for an
empty set. Absent edges propagate `none`. Backward navigation takes finite unions and images
to remove duplicates. The last-character identity requires positive order; forward and
backward also cover order zero. Maximum-order nodes use the primitives directly.

Source: C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane,
"Variable-order de Bruijn graphs" (2014), Sections 3–4,
https://doi.org/10.48550/arXiv.1411.2718. -/
public theorem variableOrder_navigation_reduction {α : Type*}
    [LinearOrder α] [Fintype α] (σ K : ℕ) (sentinel : α)
    (rows : List (List α)) (choose : Finset (List α) → Option (List α))
    (hσ : Fintype.card α = σ + 1) (hσpos : 0 < σ)
    (hsentinel : ∀ a : α, sentinel ≤ a)
    (hlength : ∀ w ∈ rows, w.length = K + 1) (hdistinct : rows.Nodup)
    (hsorted : rows.Pairwise RowLE) (hpadding : SentinelPadding K sentinel rows)
    (hterminal : TerminalUnique sentinel rows)
    (hchoose : ∀ s : Finset (List α),
      (choose s = none ↔ s = ∅) ∧ ∀ u, choose s = some u → u ∈ s) :
    rows.length ≤ σ * (nodes K rows K).card ∧
    (∀ k, k ≤ K → ∀ v ∈ nodes K rows k,
      ∃ i j, IsNodeInterval rows v i j) ∧
    (∀ k, k < K → ∀ v ∈ nodes K rows k,
      (∀ a : α, forward K sentinel rows v a =
        (maxlen K sentinel rows choose v (some a)).bind fun u =>
          (forward K sentinel rows u a).map fun w => shorter w k) ∧
      (0 < k → lastchar v = (maxlen K sentinel rows choose v none).bind lastchar) ∧
      backward K sentinel rows v = (longer K rows v (k + 1)).biUnion fun u =>
        match maxlen K sentinel rows choose u none with
        | none => ∅
        | some w => (backward K sentinel rows w).image fun p => shorter p k) := by
  classical
  have hM := isBOSSMatrix_rowMatrix sentinel hlength hdistinct hsorted
  have hmx := compatibleMaxlen_spec hlength sentinel hchoose
  refine ⟨padded_edges_bound hlength hdistinct hterminal hσ hσpos hsentinel,
    fun k _ v hv => padded_interval hlength hM hv, ?_⟩
  intro k hk v hv
  have hvl := length_of_mem_nodes hlength hk.le hv
  have hl : v.length < K := hvl ▸ hk
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases ha : a = sentinel
    · subst a
      have hf (u : List α) : forward K sentinel rows u sentinel = none := by
        simp [forward, HasOutEdge]
      rw [hf]
      cases maxlen K sentinel rows choose v (some sentinel) <;> simp [hf]
    · rw [padded_forward_eq hlength hpadding ha hl.le,
        forward_eq_bind_maxlen hM hl.le (hasTargets_rowMatrix hlength hpadding ha) hmx]
      have hc : (some a : Option α) ≠ some sentinel := fun he => ha (Option.some.inj he)
      have he : compatibleMaxlen K sentinel rows choose v (some a) =
          maxlen K sentinel rows choose v (some a) := by
        simp [compatibleMaxlen, hc]
      rw [he]
      cases hβ : maxlen K sentinel rows choose v (some a) with
      | none => rfl
      | some β =>
        have hb : β ∈ compatibleMaxlen K sentinel rows choose v (some a) := by
          rw [he, hβ]
          simp
        have hlen := length_of_isMaxlen hM ((hmx _ _).1 _ hb)
        simp only [Option.bind_some, ← padded_forward_eq hlength hpadding ha hlen.le, hvl]
  · intro hk₀
    have hv₀ : v ≠ [] := by
      intro he
      simp [he] at hvl
      omega
    simpa [compatibleMaxlen] using lastchar_eq_bind_maxlen hmx
      (isNode_of_mem_nodes hlength hv sentinel) hv₀
  · change backward K sentinel rows v = backwardViaLift K k sentinel rows choose v
    simpa only [hvl] using padded_backward_reduction hlength hpadding hM hmx hl

end WantedExt.Biology.VariableOrderDeBruijnWanted
