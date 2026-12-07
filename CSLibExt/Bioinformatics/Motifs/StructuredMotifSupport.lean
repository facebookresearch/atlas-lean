/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Interval.Basic

/-!
# Suffix support for repeated structured motifs

Sequence support counts the sequences with a match; weighted support counts full tuples of start
positions, including different matches in the same sequence. For nonoverlapping components of
fixed positive lengths, forgetting the first component has fibers bounded by the span of its gap.
Iterating gives the suffix bound independently of the component matching rule.

Reference: Y. Zhang and M. J. Zaki, *EXMOTIF: efficient structured motif extraction*,
Algorithms for Molecular Biology 1 (2006), 21. The Introduction defines structured motifs and
both weighted support and sequence support. Theorem 1 in “Solving repeated structured motif
identification problem” gives the suffix bound.
<https://doi.org/10.1186/1748-7188-1-21>
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.StructuredMotifSupport

variable {α ι : Type*}

/-- The number of permitted gap lengths. -/
def gapSpan (g : NonemptyInterval ℕ) : ℕ := g.snd - g.fst + 1

/-- Every gap range permits at least one length. -/
theorem one_le_gapSpan (g : NonemptyInterval ℕ) : 1 ≤ gapSpan g := Nat.le_add_left 1 _

/-- A component starting at `p` with length `n` may precede one starting at `t` when
`p + n + g.fst ≤ t ∧ t ≤ p + n + g.snd`: the components do not overlap and the number
`t - (p + n)` of intervening positions lies in `g`. -/
def GapAllows (g : NonemptyInterval ℕ) (p n t : ℕ) : Prop :=
  p + n + g.fst ≤ t ∧ t ≤ p + n + g.snd
  deriving Decidable

/-- Admissible consecutive starts are precisely those separated by the component length and
some permitted gap. For given starts the gap is their distance minus the component length. -/
theorem gapAllows_iff_exists_gap (g : NonemptyInterval ℕ) (p n t : ℕ) :
    GapAllows g p n t ↔ ∃ d ∈ g, p + n + d = t := by
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨t - (p + n), ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨d, ⟨hl, hu⟩, rfl⟩
    exact ⟨Nat.add_le_add_left hl _, Nat.add_le_add_left hu _⟩

/-- For positive length the inclusive end is `p + n - 1`. It must strictly precede `t`, and
exactly `t - (p + n - 1) - 1` unused letters lie between the components. The strict inequality
is necessary because subtraction on natural numbers is truncated. -/
theorem gapAllows_iff_end (g : NonemptyInterval ℕ) {p n t : ℕ} (hn : 0 < n) :
    GapAllows g p n t ↔
      p + n - 1 < t ∧ t - (p + n - 1) - 1 ∈ g := by
  rw [NonemptyInterval.mem_def, GapAllows]
  omega

/-- A fixed positive length and a Boolean matching rule on words of precisely that length. -/
structure Component (α : Type*) where
  /-- The length of every matching word. -/
  width : ℕ
  /-- Components consume at least one letter. -/
  width_pos : 0 < width
  /-- Tests a full window, never a truncated word from the end of a sequence. -/
  accepts : (w : List α) → w.length = width → Bool

/-- Test the window starting at zero-based position `p`, rejecting a truncated window. -/
def Component.matchesAt (c : Component α) (s : List α) (p : ℕ) : Bool :=
  let w := (s.drop p).take c.width
  if h : w.length = c.width then c.accepts w h else false

/-- Match precisely the given nonempty word. -/
def Component.exact [DecidableEq α] (w : List α) (hw : 0 < w.length) : Component α :=
  ⟨w.length, hw, fun v _ => decide (v = w)⟩

/-- Exact matching means that the substring at the given start equals the whole word. -/
theorem Component.matchesAt_exact_iff [DecidableEq α] (w : List α) (hw : 0 < w.length)
    (s : List α) (p : ℕ) :
    (exact w hw).matchesAt s p = true ↔ (s.drop p).take w.length = w := by
  change (if h : ((s.drop p).take w.length).length = w.length then
    decide ((s.drop p).take w.length = w) else false) = true ↔ _
  by_cases h : ((s.drop p).take w.length).length = w.length
  · simp [h]
  · have ne : (s.drop p).take w.length ≠ w := fun e => h (congrArg List.length e)
    simp [ne]

/-- An exact component matches at `p` if and only if its word matches there according to
`Cslib.Algorithms.Lean.StringMatching.MatchAt`. -/
theorem Component.matchesAt_exact_iff_matchAt [DecidableEq α] (w : List α) (hw : 0 < w.length)
    (s : List α) (p : ℕ) :
    (exact w hw).matchesAt s p = true ↔ Cslib.Algorithms.Lean.StringMatching.MatchAt w s p := by
  rw [matchesAt_exact_iff, Cslib.Algorithms.Lean.StringMatching.matchAt_iff]
  constructor
  · intro h
    have hp := List.prefix_iff_eq_take.mpr h.symm
    have hlen := hp.length_le
    rw [List.length_drop] at hlen
    exact ⟨by omega, hp⟩
  · exact fun h => (List.prefix_iff_eq_take.mp h.2).symm

/-- Match full-length words that differ from `w` in at most `ε` coordinates. -/
def Component.substitutions [DecidableEq α] (w : List α) (hw : 0 < w.length) (ε : ℕ) :
    Component α :=
  ⟨w.length, hw, fun v h => decide (hammingDist w.get (fun j => v.get (j.cast h.symm)) ≤ ε)⟩

/-- Bounded substitutions require a complete window, with its Hamming distance computed on
exactly the coordinates of the pattern word. -/
theorem Component.matchesAt_substitutions_iff [DecidableEq α] (w : List α) (hw : 0 < w.length)
    (ε : ℕ) (s : List α) (p : ℕ) :
    (substitutions w hw ε).matchesAt s p = true ↔
      let v := (s.drop p).take w.length
      ∃ h : v.length = w.length, hammingDist w.get (fun j => v.get (j.cast h.symm)) ≤ ε := by
  let v := (s.drop p).take w.length
  change (if h : v.length = w.length then
    decide (hammingDist w.get (fun j => v.get (j.cast h.symm)) ≤ ε) else false) = true ↔ _
  by_cases h : v.length = w.length <;> simp [h, v]

/-- A structured motif alternates components and gaps, beginning and ending with a component. -/
inductive StructuredMotif (α : Type*) where
  /-- A single fixed-length component. -/
  | single (c : Component α)
  /-- Prepend one component and the gap separating it from the remaining motif. -/
  | cons (c : Component α) (g : NonemptyInterval ℕ) (rest : StructuredMotif α)

/-- Gap ranges in left-to-right order; the number of components is one more than this length. -/
def StructuredMotif.gaps : StructuredMotif α → List (NonemptyInterval ℕ)
  | .single _ => []
  | .cons _ g t => g :: t.gaps

/-- The nonempty suffix beginning at component `i`, numbered from zero. -/
def StructuredMotif.suffix : (m : StructuredMotif α) → Fin (m.gaps.length + 1) → StructuredMotif α
  | .single c, _ => .single c
  | .cons c g t, i => Fin.cases (.cons c g t) (fun j => t.suffix j) i

/-- Product of the spans of exactly the gaps discarded in passing to suffix `i`. -/
def gapSpanProd (m : StructuredMotif α) (i : Fin (m.gaps.length + 1)) : ℕ :=
  ((m.gaps.take i.val).map gapSpan).prod

/-- A tuple of start positions with exactly one entry for each component. -/
abbrev StructuredMotif.Starts : StructuredMotif α → Type
  | .single _ => ℕ
  | .cons _ _ t => ℕ × t.Starts

/-- Position tuples have decidable equality, without requiring equality of matchers. -/
instance StructuredMotif.decEqStarts : (m : StructuredMotif α) → DecidableEq m.Starts
  | .single _ => inferInstanceAs (DecidableEq ℕ)
  | .cons _ _ t =>
    letI := t.decEqStarts
    inferInstanceAs (DecidableEq (ℕ × t.Starts))

/-- The first coordinate of a nonempty tuple of starts. -/
def StructuredMotif.firstStart : (m : StructuredMotif α) → m.Starts → ℕ
  | .single _, p => p
  | .cons _ _ _, p => p.1

/-- All component starts at which the complete matching window exists and is accepted. -/
def Component.starts (c : Component α) (s : List α) : Finset ℕ :=
  (Finset.range s.length).filter fun p => c.matchesAt s p = true

/-- All matching position tuples in one sequence, counting alternative placements separately. -/
def occurrencesSeq (m : StructuredMotif α) (s : List α) : Finset m.Starts :=
  match m with
  | .single c => c.starts s
  | .cons c g t =>
    ((c.starts s) ×ˢ (occurrencesSeq t s)).filter fun z =>
      GapAllows g z.1 c.width (t.firstStart z.2)

/-- Occurrences in a finite collection, tagged by the sequence index. -/
def occurrences [Fintype ι] (m : StructuredMotif α) (S : ι → List α) : Finset (Σ _ : ι, m.Starts) :=
  Finset.univ.sigma fun j => occurrencesSeq m (S j)

/-- Weighted support counts all occurrences, including repetitions in one sequence. -/
def weightedSupport [Fintype ι] (m : StructuredMotif α) (S : ι → List α) : ℕ :=
  ∑ j, (occurrencesSeq m (S j)).card

/-- Sequence support counts the indices with at least one occurrence. -/
def sequenceSupport [Fintype ι] (m : StructuredMotif α) (S : ι → List α) : ℕ :=
  (Finset.univ.filter fun j => 0 < (occurrencesSeq m (S j)).card).card

/-- Membership after prepending amounts to a head match, a suffix occurrence, and a valid gap. -/
theorem mem_occurrencesSeq_cons {c : Component α} {g : NonemptyInterval ℕ} {m : StructuredMotif α}
    {s : List α} {p : ℕ} {v : m.Starts} :
    (p, v) ∈ occurrencesSeq (.cons c g m) s ↔
      (p ∈ c.starts s ∧ v ∈ occurrencesSeq m s) ∧ GapAllows g p c.width (m.firstStart v) := by
  change (p, v) ∈ ((c.starts s) ×ˢ (occurrencesSeq m s)).filter
    (fun z : ℕ × m.Starts => GapAllows g z.1 c.width (m.firstStart z.2)) ↔ _
  rw [Finset.mem_filter, Finset.mem_product]

/-- Counting the tagged occurrence set gives the weighted support. -/
theorem card_occurrences [Fintype ι] (m : StructuredMotif α) (S : ι → List α) :
    (occurrences m S).card = weightedSupport m S := Finset.card_sigma _ _

/-- Sequence support is at most weighted support. -/
theorem sequenceSupport_le_weightedSupport [Fintype ι] (m : StructuredMotif α) (S : ι → List α) :
    sequenceSupport m S ≤ weightedSupport m S := by
  unfold sequenceSupport weightedSupport
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun j _ => by split <;> omega

/-- Each tail tuple `v` has at most `gapSpan g` extensions to occurrences of the full motif,
at most one for each permitted gap length. -/
theorem card_extension_fiber_le (c : Component α) (g : NonemptyInterval ℕ) (m : StructuredMotif α)
    (s : List α) (v : m.Starts) :
    ((occurrencesSeq (.cons c g m) s).filter (fun z : ℕ × m.Starts => z.2 = v)).card ≤
      gapSpan g := by
  let F := (occurrencesSeq (.cons c g m) s).filter (fun z : ℕ × m.Starts => z.2 = v)
  let gap (z : ℕ × m.Starts) := m.firstStart v - (z.1 + c.width)
  have valid {z : ℕ × m.Starts} (hz : z ∈ F) :
      z.2 = v ∧ GapAllows g z.1 c.width (m.firstStart v) := by
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hz
    exact ⟨hv, hv ▸ (mem_occurrencesSeq_cons.mp hm).2⟩
  have bounds {z : ℕ × m.Starts} (hz : z ∈ F) :
      g.fst ≤ gap z ∧ gap z ≤ g.snd ∧ z.1 + c.width + gap z = m.firstStart v := by
    obtain ⟨hl, hu⟩ := (valid hz).2
    dsimp [gap]
    omega
  calc
    F.card ≤ (Finset.Icc g.fst g.snd).card := by
      apply Finset.card_le_card_of_injOn gap
      · intro z hz
        exact Finset.mem_Icc.mpr ⟨(bounds hz).1, (bounds hz).2.1⟩
      · intro x hx y hy heq
        apply Prod.ext _ ((valid hx).1.trans (valid hy).1.symm)
        have h₁ := (bounds hx).2.2
        have h₂ := (bounds hy).2.2
        omega
    _ = gapSpan g := by
      rw [Nat.card_Icc, gapSpan]
      have := g.fst_le_snd
      omega

/-- The weighted support of `cons c g m` is at most the weighted support of `m` times the
number `gapSpan g` of permitted gap lengths. -/
theorem weightedSupport_cons_le [Fintype ι] (c : Component α) (g : NonemptyInterval ℕ)
    (m : StructuredMotif α) (S : ι → List α) :
    weightedSupport (.cons c g m) S ≤ weightedSupport m S * gapSpan g := by
  unfold weightedSupport
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun z : ℕ × m.Starts => z.2)
  · exact fun z hz => (mem_occurrencesSeq_cons.mp hz).1.2
  · exact fun v _ => card_extension_fiber_le c g m (S j) v

/-- Dropping no components leaves the whole motif. -/
@[simp] theorem StructuredMotif.suffix_zero (m : StructuredMotif α) : m.suffix 0 = m := by
  cases m <;> rfl

/-- No gaps are lost at the first component. -/
@[simp] theorem gapSpanProd_zero (m : StructuredMotif α) : gapSpanProd m 0 = 1 := rfl

/-- Discarding the head gap contributes exactly its span to the product. -/
theorem gapSpanProd_cons_succ (c : Component α) (g : NonemptyInterval ℕ) (m : StructuredMotif α)
    (i : Fin (m.gaps.length + 1)) :
    gapSpanProd (.cons c g m) i.succ = gapSpan g * gapSpanProd m i := rfl

/-- All products of discarded gap spans are positive, including the empty product. -/
theorem gapSpanProd_pos (m : StructuredMotif α) (i : Fin (m.gaps.length + 1)) :
    0 < gapSpanProd m i := by
  induction m with
  | single c =>
    change 0 < (([].take i.val).map gapSpan).prod
    simp
  | cons c g t ih =>
    refine Fin.cases (by simp) (fun j => ?_) i
    exact Nat.mul_pos (one_le_gapSpan g) (ih j)

private theorem sequenceSupport_cons_le [Fintype ι] (c : Component α) (g : NonemptyInterval ℕ)
    (m : StructuredMotif α) (S : ι → List α) :
    sequenceSupport (.cons c g m) S ≤ sequenceSupport m S := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_pos.mpr ⟨z.2, (mem_occurrencesSeq_cons.mp hz).1.2⟩⟩

/-- The sequence support of `m` is at most the sequence support of its suffix `m.suffix i`. -/
theorem sequenceSupport_le_suffix [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) : sequenceSupport m S ≤ sequenceSupport (m.suffix i) S := by
  induction m with
  | single c => exact le_rfl
  | cons c g t ih =>
    exact Fin.cases le_rfl (fun j => (sequenceSupport_cons_le c g t S).trans (ih j)) i

/-- Zhang and Zaki's suffix bound (Theorem 1): the weighted support of `m` is at most the
weighted support of its suffix `m.suffix i` times `gapSpanProd m i`, the product of the spans
of the first `i` gap ranges. -/
theorem weightedSupport_le_suffix_mul [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) :
    weightedSupport m S ≤ weightedSupport (m.suffix i) S * gapSpanProd m i := by
  induction m with
  | single c =>
    change weightedSupport (.single c) S ≤ weightedSupport (.single c) S *
      (([].take i.val).map gapSpan).prod
    simp
  | cons c g t ih =>
    refine Fin.cases (by simp) (fun j => ?_) i
    change weightedSupport (.cons c g t) S ≤ weightedSupport (t.suffix j) S *
      (gapSpan g * gapSpanProd t j)
    rw [Nat.mul_left_comm, Nat.mul_comm (gapSpan g)]
    exact (weightedSupport_cons_le c g t S).trans (Nat.mul_le_mul_right _ (ih j))

/-- If `m` has weighted support at least `q`, then `q` is at most the weighted support of
`m.suffix i` times `gapSpanProd m i`. -/
theorem quorum_le_suffix_mul [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) {q : ℕ} (hq : q ≤ weightedSupport m S) :
    q ≤ weightedSupport (m.suffix i) S * gapSpanProd m i :=
  hq.trans (weightedSupport_le_suffix_mul m S i)

/-- If `m` has weighted support at least `q`, then `q / gapSpanProd m i`, computed in the
reals, is at most the weighted support of `m.suffix i`. -/
theorem quorum_div_le_suffix [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) {q : ℕ} (hq : q ≤ weightedSupport m S) :
    (q : ℝ) / gapSpanProd m i ≤ weightedSupport (m.suffix i) S := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (gapSpanProd_pos m i))).mpr
  exact_mod_cast quorum_le_suffix_mul m S i hq

/-- The weighted support of `m` divided by `gapSpanProd m i`, computed in the reals, is at
most the weighted support of `m.suffix i`. -/
theorem weightedSupport_div_le_suffix [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) :
    (weightedSupport m S : ℝ) / gapSpanProd m i ≤ weightedSupport (m.suffix i) S :=
  (div_le_iff₀ (Nat.cast_pos.mpr (gapSpanProd_pos m i))).mpr
    (by exact_mod_cast weightedSupport_le_suffix_mul m S i)

/-- If `m` has weighted support at least `q`, then `m.suffix i` has weighted support at least
`⌈q / gapSpanProd m i⌉`, written `(q + gapSpanProd m i - 1) / gapSpanProd m i`. -/
theorem quorum_ceil_le_suffix [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) {q : ℕ} (hq : q ≤ weightedSupport m S) :
    (q + gapSpanProd m i - 1) / gapSpanProd m i ≤ weightedSupport (m.suffix i) S := by
  apply (Nat.div_le_iff_le_mul (gapSpanProd_pos m i)).mpr
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (quorum_le_suffix_mul m S i hq) _) 1

/-- If the weighted support of `m.suffix i` times `gapSpanProd m i` is less than `q`, then
the weighted support of `m` is less than `q`. -/
theorem weightedSupport_lt_of_suffix_lt [Fintype ι] (m : StructuredMotif α) (S : ι → List α)
    (i : Fin (m.gaps.length + 1)) {q : ℕ}
    (h : weightedSupport (m.suffix i) S * gapSpanProd m i < q) :
    weightedSupport m S < q := (weightedSupport_le_suffix_mul m S i).trans_lt h

/-- The exact component consisting of one letter. -/
def Component.letter [DecidableEq α] (a : α) : Component α := exact [a] (by simp)

/-- In `GCTTT`, `G[1,3]T` has weighted support `3` while its prefix `G` has weighted support
`1`, showing that weighted support can strictly increase when a component is appended. -/
theorem weightedSupport_counterexample :
    let g := Component.letter 'G'
    let m := StructuredMotif.cons g ⟨(1, 3), by decide⟩ (.single (.letter 'T'))
    let S := fun _ : Unit => "GCTTT".toList
    weightedSupport m S = 3 ∧ weightedSupport (.single g) S = 1 ∧
      weightedSupport (.single g) S < weightedSupport m S := by decide

/-- In `GGGT`, `G[0,2]T` has weighted support `3` and its suffix `T` has weighted support
`1`, attaining the suffix bound with gap span `3`. -/
theorem weightedSupport_suffix_bound_attained :
    let m := StructuredMotif.cons (.letter 'G') ⟨(0, 2), by decide⟩ (.single (.letter 'T'))
    let S := fun _ : Unit => "GGGT".toList
    weightedSupport m S = 3 ∧ weightedSupport (m.suffix 1) S = 1 ∧
      weightedSupport m S = weightedSupport (m.suffix 1) S * gapSpanProd m 1 := by decide

end Cslib.Bioinformatics.Motifs.StructuredMotifSupport
