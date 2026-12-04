/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SparseRNAAlignment

/-!
# Tests for optimal pair matchings in sparse RNA structure alignment

The fixtures are the RNAs `a = [1, 2, 3, 2, 1, 4, 3]` and `b = [1, 3, 2, 2, 4, 4, 2]` with the
structures `PA = {(0, 5), (1, 4)}` and `PB = {(0, 6), (2, 5)}`, the base-pair score
`Sstr p q = 13 + l(q) - 3 l(p)` and the loop score `Sseq u v = 3 Σu - Σv - 1`, which is
superadditive. The four matchings `((0, 5), (0, 6))`, `((0, 5), (2, 5))`, `((1, 4), (0, 6))`
and `((1, 4), (2, 5))` give six alignments of the whole RNAs, with scores 29, 28, 33, 31, 36 and
35; the first and last matchings pass the detection test and the middle two fail it. The score
`SstrD`, which penalizes the pair `(0, 5)`, makes `((0, 5), (0, 6))` dominated but not
`((0, 5), (1, 2))`, since `(1, 2)` encloses no pseudo pair; with the structure `{(1, 2)}` for the
second RNA, that matching is an optimal pair matching. With the constant base-pair score 1,
`((1, 4), (2, 5))` is dominated with equality.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.SparseRNAAlignment

open Domains.Biology.ComputationalBiology.SparseRNAAlignment Cslib.Bioinformatics.RNA.Zuker

/-- The first RNA. -/
def a : List ℕ := [1, 2, 3, 2, 1, 4, 3]

/-- The second RNA. -/
def b : List ℕ := [1, 3, 2, 2, 4, 4, 2]

/-- The structure of the first RNA. -/
def PA : Finset (ℕ × ℕ) := {(0, 5), (1, 4)}

/-- The structure of the second RNA. -/
def PB : Finset (ℕ × ℕ) := {(0, 6), (2, 5)}

/-- A base-pair substitution score that is not symmetric in its arguments. -/
def Sstr (p q : ℕ × ℕ) : ℤ := 13 + q.1 - 3 * p.1

/-- A base-pair score that penalizes the pair `(0, 5)` of the first RNA. -/
def SstrD (p q : ℕ × ℕ) : ℤ := if p = (0, 5) then -20 else 13 + q.1 - 3 * p.1

/-- A loop score that depends on the contents of both loop regions. -/
def Sseq (u v : List ℕ) : ℤ := 3 * (u.sum : ℤ) - (v.sum : ℤ) - 1

/-- The sorted cut points from a list that is strictly increasing in its first coordinates and
lists exactly the cut points; proved here from the definition of `cuts`. -/
theorem cuts_eq {𝒜 : Finset ((ℕ × ℕ) × (ℕ × ℕ))} {l : List (ℕ × ℕ)}
    (hl : l.Pairwise (fun x y => x.1 < y.1)) (hset : cutSet 𝒜 = (l.map toLex).toFinset) :
    cuts 𝒜 = l := by
  have hp : (l.map toLex).Pairwise (fun x y => x < y) :=
    List.pairwise_map.2 (hl.imp fun h => Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  have hs : ((l.map toLex).toFinset).sort = l.map toLex :=
    (List.toFinset_sort _ (hp.imp ne_of_lt)).2 (hp.imp le_of_lt)
  unfold cuts
  rw [hset, hs, List.map_map]
  exact List.map_id l

/-- Evaluates `score` on an explicit alignment whose sorted cut points are the given list. -/
syntax "score_eval " term : tactic

macro_rules
  | `(tactic| score_eval $l) =>
    `(tactic| (rw [score, cuts_eq (l := $l) (by decide) (by decide)]; decide))

/-- A region score from an explicit list of the alignments of the regions; proved here from
the definition of `regionScore`. -/
theorem regionScore_eq (Str : ℕ × ℕ → ℕ × ℕ → ℤ) {s t s' t' : ℕ}
    {S : Finset (Finset ((ℕ × ℕ) × (ℕ × ℕ)))} {v : ℤ}
    (hS : regionAlignments PA PB s t s' t' = S)
    (hmem : ∃ 𝒜 ∈ S, score Str Sseq a b s t s' t' 𝒜 = v)
    (hub : ∀ 𝒜 ∈ S, score Str Sseq a b s t s' t' 𝒜 ≤ v) :
    regionScore Str Sseq a b PA PB s t s' t' = v := by
  unfold regionScore
  refine le_antisymm (Finset.sup'_le _ _ fun 𝒜 h => hub 𝒜 (hS ▸ h)) ?_
  obtain ⟨𝒜, h, e⟩ := hmem
  exact e ▸ Finset.le_sup' (score Str Sseq a b s t s' t') (hS ▸ h)

/-! ### Juxtaposition and regions -/

example : Before (0, 2) (3, 4) := by decide
example : ¬ Before (0, 3) (2, 5) := by decide
example : ¬ Before (0, 3) (3, 5) := by decide
example : InRegion 1 4 (1, 3) := by decide
example : InRegion 1 4 (3, 1) := by decide
example : ¬ InRegion 1 4 (0, 3) := by decide
example : ¬ InRegion 1 4 (1, 4) := by decide
example : ¬ InRegion 1 4 (4, 2) := by decide
example : ¬ InRegion 1 4 (2, 0) := by decide

/-! ### Alignments -/

example : IsStructureAlignment PA PB {((0, 5), (0, 6)), ((1, 4), (2, 5))} := by decide
example : ¬ IsStructureAlignment PA PB {((0, 5), (0, 6)), ((0, 5), (2, 5))} := by decide
example : ¬ IsStructureAlignment PA PB {((0, 5), (0, 6)), ((1, 4), (0, 6))} := by decide
example : ¬ IsStructureAlignment PA PB {((0, 5), (2, 5)), ((1, 4), (0, 6))} := by decide
example : ¬ IsStructureAlignment PA PB {((0, 5), (1, 4))} := by decide
example : IsStructureAlignment {(0, 1), (2, 4)} {(0, 2), (3, 4)}
    {((0, 1), (0, 2)), ((2, 4), (3, 4))} := by decide
example : ¬ IsStructureAlignment {(0, 1), (2, 4)} {(0, 2), (3, 4)}
    {((0, 1), (3, 4)), ((2, 4), (0, 2))} := by decide
example : ¬ IsStructureAlignment PA {(0, 2), (3, 4)} {((0, 5), (0, 2)), ((1, 4), (3, 4))} := by
  decide

example : ¬ IsStructureAlignment {(3, 1)} {(0, 1), (2, 4)}
    {((3, 1), (0, 1)), ((3, 1), (2, 4))} := by decide
example : ¬ IsStructureAlignment {(0, 1), (2, 4)} {(3, 1)}
    {((0, 1), (3, 1)), ((2, 4), (3, 1))} := by decide
example : ¬ IsStructureAlignment {(3, 1), (2, 0)} {(0, 5), (1, 4)}
    {((3, 1), (0, 5)), ((2, 0), (1, 4))} := by decide

example : IsRegionAlignment PA PB 0 6 2 6 {((0, 5), (2, 5))} := by decide
example : ¬ IsRegionAlignment PA PB 0 5 0 7 {((0, 5), (0, 6))} := by decide
example : ¬ IsRegionAlignment PA PB 0 6 1 6 {((0, 5), (0, 6))} := by decide

theorem regionAlignments_0707 : regionAlignments PA PB 0 7 0 7 =
    {∅, {((0, 5), (0, 6))}, {((0, 5), (2, 5))}, {((1, 4), (0, 6))}, {((1, 4), (2, 5))},
      {((0, 5), (0, 6)), ((1, 4), (2, 5))}} := by decide

theorem regionAlignments_0607 : regionAlignments PA PB 0 6 0 7 =
    {∅, {((0, 5), (0, 6))}, {((0, 5), (2, 5))}, {((1, 4), (0, 6))}, {((1, 4), (2, 5))},
      {((0, 5), (0, 6)), ((1, 4), (2, 5))}} := by decide

example : regionAlignments PA PB 1 5 0 7 = {∅, {((1, 4), (0, 6))}, {((1, 4), (2, 5))}} := by
  decide

theorem regionAlignments_0626 : regionAlignments PA PB 0 6 2 6 =
    {∅, {((0, 5), (2, 5))}, {((1, 4), (2, 5))}} := by decide

theorem regionAlignments_1516 : regionAlignments PA PB 1 5 1 6 = {∅, {((1, 4), (2, 5))}} := by
  decide

theorem regionAlignments_1526 : regionAlignments PA PB 1 5 2 6 = {∅, {((1, 4), (2, 5))}} := by
  decide

/-! ### Cut points, loop scores and scores -/

example : cutSet {((0, 5), (0, 6)), ((1, 4), (2, 5))} =
    {toLex (0, 0), toLex (1, 2), toLex (4, 5), toLex (5, 6)} := by decide
example : cuts {((0, 5), (0, 6)), ((1, 4), (2, 5))} = [(0, 0), (1, 2), (4, 5), (5, 6)] :=
  cuts_eq (by decide) (by decide)
example : cuts {((1, 4), (0, 6))} = [(1, 0), (4, 6)] := cuts_eq (by decide) (by decide)
example : loopScore Sseq a b [(1, 2), (4, 5)] 0 7 0 7 = 24 := by decide
example : loopScore Sseq a b [] 2 4 3 5 = 8 := by decide
example : score Sstr Sseq a b 0 7 0 7 {((0, 5), (0, 6)), ((1, 4), (2, 5))} = 35 := by
  score_eval [(0, 0), (1, 2), (4, 5), (5, 6)]
example : score Sstr Sseq a b 0 7 0 7 {((1, 4), (0, 6))} = 31 := by score_eval [(1, 0), (4, 6)]

/-! ### Optimal scores -/

theorem regionScore_0707 : regionScore Sstr Sseq a b PA PB 0 7 0 7 = 36 := by
  refine regionScore_eq Sstr regionAlignments_0707 ⟨{((1, 4), (2, 5))}, by decide, ?_⟩ ?_
  · score_eval [(1, 2), (4, 5)]
  · intro 𝒜 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · score_eval []
    · score_eval [(0, 0), (5, 6)]
    · score_eval [(0, 2), (5, 5)]
    · score_eval [(1, 0), (4, 6)]
    · score_eval [(1, 2), (4, 5)]
    · score_eval [(0, 0), (1, 2), (4, 5), (5, 6)]

theorem regionScore_0607 : regionScore Sstr Sseq a b PA PB 0 6 0 7 = 27 := by
  refine regionScore_eq Sstr regionAlignments_0607 ⟨{((1, 4), (2, 5))}, by decide, ?_⟩ ?_
  · score_eval [(1, 2), (4, 5)]
  · intro 𝒜 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · score_eval []
    · score_eval [(0, 0), (5, 6)]
    · score_eval [(0, 2), (5, 5)]
    · score_eval [(1, 0), (4, 6)]
    · score_eval [(1, 2), (4, 5)]
    · score_eval [(0, 0), (1, 2), (4, 5), (5, 6)]

theorem regionScore_0626 : regionScore Sstr Sseq a b PA PB 0 6 2 6 = 33 := by
  refine regionScore_eq Sstr regionAlignments_0626 ⟨{((1, 4), (2, 5))}, by decide, ?_⟩ ?_
  · score_eval [(1, 2), (4, 5)]
  · intro 𝒜 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · score_eval []
    · score_eval [(0, 2), (5, 5)]
    · score_eval [(1, 2), (4, 5)]

theorem regionScore_1516 (Str : ℕ × ℕ → ℕ × ℕ → ℤ) (h : Str (1, 4) (2, 5) = 12) :
    regionScore Str Sseq a b PA PB 1 5 1 6 = 15 := by
  refine regionScore_eq Str regionAlignments_1516 ⟨{((1, 4), (2, 5))}, by decide, ?_⟩ ?_
  · rw [score, cuts_eq (l := [(1, 2), (4, 5)]) (by decide) (by decide),
      Finset.sum_singleton, h]
    decide
  · intro 𝒜 h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl
    · rw [score, cuts_eq (l := []) (by decide) (by decide), Finset.sum_empty]
      decide
    · rw [score, cuts_eq (l := [(1, 2), (4, 5)]) (by decide) (by decide),
        Finset.sum_singleton, h]
      decide

theorem regionScore_1526 (Str : ℕ × ℕ → ℕ × ℕ → ℤ) (h : Str (1, 4) (2, 5) = 12) :
    regionScore Str Sseq a b PA PB 1 5 2 6 = 18 := by
  refine regionScore_eq Str regionAlignments_1526 ⟨{((1, 4), (2, 5))}, by decide, ?_⟩ ?_
  · rw [score, cuts_eq (l := [(1, 2), (4, 5)]) (by decide) (by decide),
      Finset.sum_singleton, h]
    decide
  · intro 𝒜 h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl
    · rw [score, cuts_eq (l := []) (by decide) (by decide), Finset.sum_empty]
      decide
    · rw [score, cuts_eq (l := [(1, 2), (4, 5)]) (by decide) (by decide),
        Finset.sum_singleton, h]
      decide

theorem regionScore_1526_tie (Str : ℕ × ℕ → ℕ × ℕ → ℤ) (h : Str (1, 4) (2, 5) = 3) :
    regionScore Str Sseq a b PA PB 1 5 2 6 = 11 := by
  refine regionScore_eq Str regionAlignments_1526 ⟨∅, by decide, ?_⟩ ?_
  · rw [score, cuts_eq (l := []) (by decide) (by decide), Finset.sum_empty]
    decide
  · intro 𝒜 h'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h'
    rcases h' with rfl | rfl
    · rw [score, cuts_eq (l := []) (by decide) (by decide), Finset.sum_empty]
      decide
    · rw [score, cuts_eq (l := [(1, 2), (4, 5)]) (by decide) (by decide),
        Finset.sum_singleton, h]
      decide

theorem regionScore_empty (Str : ℕ × ℕ → ℕ × ℕ → ℤ) {s t s' t' : ℕ}
    (hS : regionAlignments PA PB s t s' t' = {∅}) :
    regionScore Str Sseq a b PA PB s t s' t' = Sseq (a.extract s t) (b.extract s' t') := by
  refine regionScore_eq Str hS ⟨∅, Finset.mem_singleton_self _, ?_⟩ ?_
  · rw [score, cuts_eq (l := []) (by decide) (by decide)]
    simp [loopScore]
  · intro 𝒜 h
    rw [Finset.mem_singleton] at h
    subst h
    rw [score, cuts_eq (l := []) (by decide) (by decide)]
    simp [loopScore]

example : matchedScore Sstr Sseq a b PA PB (0, 5) (0, 6) = 28 := by
  rw [matchedScore, regionScore_1516 Sstr (by decide)]
  decide

example : matchedScore Sstr Sseq a b PA PB (1, 4) (2, 5) = 20 := by
  rw [matchedScore, regionScore_empty Sstr (by decide)]
  decide

example : matchedScore Sstr Sseq a b PA PB (0, 5) (2, 5) = 32 := by
  rw [matchedScore, regionScore_empty Sstr (by decide)]
  decide

/-! ### Superadditivity, the detection test and domination -/

example : IsSuperadditive Sseq := by
  intro u u' v v'
  simp only [Sseq, List.sum_append, Nat.cast_add]
  omega

example : IsSuperadditive (fun _ _ : List ℕ => (0 : ℤ)) := fun _ _ _ _ => le_rfl

example : ¬ IsSuperadditive (fun u _ : List ℕ => if u = [] then (1 : ℤ) else 0) := fun h => by
  have := h [] [] [] []
  simp at this

example (S : List ℕ → List ℕ → ℤ) (h : IsSuperadditive S) :
    S [1] [2] + S [3] [4] ≤ S [1, 3] [2, 4] :=
  h [1] [2] [3] [4]

example : IsKept Sstr Sseq a b PA PB (0, 5) (0, 6) := by
  rw [IsKept, matchedScore, regionScore_0607, regionScore_1516 Sstr (by decide)]
  decide

example : IsKept Sstr Sseq a b PA PB (1, 4) (2, 5) := by
  rw [IsKept, matchedScore, regionScore_1526 Sstr (by decide), regionScore_empty Sstr (by decide)]
  decide

example : IsKept (fun _ _ => 3) Sseq a b PA PB (1, 4) (2, 5) := by
  rw [IsKept, matchedScore, regionScore_1526_tie _ rfl, regionScore_empty _ (by decide)]
  decide

example : ¬ IsKept Sstr Sseq a b PA PB (0, 5) (2, 5) := by
  rw [IsKept, matchedScore, regionScore_0626, regionScore_empty Sstr (by decide)]
  decide

theorem isDominated_SstrD : IsDominated SstrD Sseq a b PA PB (0, 5) (0, 6) := by
  refine ⟨(1, 4), (2, 5), by decide, by decide, by decide, by decide, ?_⟩
  rw [matchedScore, regionScore_1516 SstrD (by decide), regionScore_1526 SstrD (by decide),
    regionScore_empty SstrD (s := 0) (t := 1) (s' := 0) (t' := 2) (by decide),
    regionScore_empty SstrD (s := 5) (t := 6) (s' := 6) (t' := 7) (by decide)]
  decide

example : IsDominated (fun _ _ => 1) Sseq a b PA PB (1, 4) (2, 5) := by
  refine ⟨(3, 3), (3, 3), by decide, by decide, by decide, by decide, ?_⟩
  rw [matchedScore, regionScore_empty _ (s := 2) (t := 4) (s' := 3) (t' := 5) (by decide),
    regionScore_empty _ (s := 1) (t := 3) (s' := 2) (t' := 3) (by decide),
    regionScore_empty _ (s := 3) (t := 4) (s' := 3) (t' := 4) (by decide),
    regionScore_empty _ (s := 4) (t := 5) (s' := 4) (t' := 6) (by decide)]
  decide

example : ¬ IsDominated Sstr Sseq a b PA PB (1, 2) (0, 6) := by
  rintro ⟨q, q', h₁, -, h₃, -, -⟩
  unfold Encloses at h₃
  omega

example : ¬ IsDominated SstrD Sseq a b PA PB (0, 5) (1, 2) := by
  rintro ⟨q, q', -, h₂, -, h₄, -⟩
  unfold Encloses at h₄
  omega

example : IsOPM SstrD Sseq a b PA {(1, 2)} (0, 5) (1, 2) :=
  ⟨by decide, by decide, fun ⟨_, _, _, h₂, _, h₄, _⟩ => by unfold Encloses at h₄; omega⟩

example : ¬ IsOPM SstrD Sseq a b PA PB (0, 5) (0, 6) := fun h => h.2.2 isDominated_SstrD

example : ¬ IsOPM Sstr Sseq a b PA PB (2, 3) (0, 6) := fun h => absurd h.1 (by decide)

example : ¬ IsOPM Sstr Sseq a b PA PB (0, 5) (1, 4) := fun h => absurd h.2.1 (by decide)

end DomainsTest.Biology.ComputationalBiology.SparseRNAAlignment
