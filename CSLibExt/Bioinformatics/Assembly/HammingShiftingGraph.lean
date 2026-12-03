/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Independence.Basic

/-!
# Hamming-shifting graphs and multi-minimizer edge detection

In the graph of Liu and Li, shifting the second read by `s` charges for `|s|` unpaired bases
and for disagreements on the overlap. Taking the best alignment gives an undirected graph on
any set of equal-length reads. Edge labels and duplicate counts are not part of the simple graph.

Liu and Li's Corollary 1 models the single-round probability as a square. Hypothesis 1 gives
uniform minimizer probabilities within each read, but does not imply this square under a shared
random ordering. For example, `{a, b}` and `{a, c}` have the same minimum exactly when `a` comes
first among the three distinct symbols: this has probability `1/3`, not `1/4`.
For independent rounds, the lower bound from the smallest probability is attained exactly
when all round probabilities coincide.

Source: Y. Liu and J. Li, “Hamming-shifting graph of genomic short reads: Efficient construction
and its application for compression”, PLOS Computational Biology 17 (2021), e1009229,
[doi:10.1371/journal.pcbi.1009229](https://doi.org/10.1371/journal.pcbi.1009229):
Introduction, Hypothesis 1, Corollary 1 and Proposition 1.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.HammingShiftingGraph

/-- For length-`L` reads over an alphabet with decidable equality and any signed shift `s`, count
mismatches on the `L - |s|` overlapping positions. A positive shift aligns the suffix of `r₁`
with the prefix of `r₂`; a negative shift exchanges their roles. An empty overlap counts zero. -/
def overlapMismatches {α : Type*} [DecidableEq α] {L : ℕ} (r₁ r₂ : Fin L → α) (s : ℤ) : ℕ :=
  hammingDist (fun i : Fin (L - s.natAbs) ↦ r₁ ⟨i.val + s.toNat, by omega⟩)
    (fun i ↦ r₂ ⟨i.val + (-s).toNat, by omega⟩)

/-- For length-`L` reads over an alphabet with decidable equality and any signed shift `s`, the
shifted distance is the overlap mismatch count plus `|s|`, including at zero shift. -/
def shiftDist {α : Type*} [DecidableEq α] {L : ℕ} (r₁ r₂ : Fin L → α) (s : ℤ) : ℕ :=
  overlapMismatches r₁ r₂ s + s.natAbs

variable {α : Type*} [DecidableEq α] {L : ℕ}

/-- For any two length-`L` reads over an alphabet with decidable equality, the distance at zero
shift is their Hamming distance. -/
@[simp] theorem shiftDist_zero (r₁ r₂ : Fin L → α) :
    shiftDist r₁ r₂ 0 = hammingDist r₁ r₂ := rfl

/-- For any two length-`L` reads over an alphabet with decidable equality, shifting by `L`
leaves no overlap and the shifted distance equals `L`, including when `L = 0`. -/
@[simp] theorem shiftDist_full (r₁ r₂ : Fin L → α) : shiftDist r₁ r₂ (L : ℤ) = L := by
  simp [shiftDist, overlapMismatches, hammingDist]

/-- For any two length-`L` reads over an alphabet with decidable equality and any integer `s`,
swapping the reads and negating `s` preserves the shifted distance. -/
theorem shiftDist_neg_swap (r₁ r₂ : Fin L → α) (s : ℤ) :
    shiftDist r₂ r₁ (-s) = shiftDist r₁ r₂ s := by
  rcases s with n | n
  · cases n <;> exact congrArg (· + _) (hammingDist_comm _ _)
  · exact congrArg (· + _) (hammingDist_comm _ _)

/-- The least shifted distance of the two reads over the integer shifts `-L ≤ s ≤ L`. -/
def mismatchingDist (r₁ r₂ : Fin L → α) : ℕ :=
  (Finset.Icc (-(L : ℤ)) L).inf' (Finset.nonempty_Icc.mpr (by omega)) (shiftDist r₁ r₂)

/-- For two length-`L` reads over an alphabet with decidable equality, every integer `s` with
`|s| ≤ L` gives an upper bound `shiftDist r₁ r₂ s` on their mismatching distance. -/
theorem mismatchingDist_le_shiftDist (r₁ r₂ : Fin L → α) (s : ℤ) (hs : s.natAbs ≤ L) :
    mismatchingDist r₁ r₂ ≤ shiftDist r₁ r₂ s :=
  Finset.inf'_le _ (Finset.mem_Icc.mpr (by omega))

/-- For any two length-`L` reads over an alphabet with decidable equality, some integer shift
of magnitude at most `L` attains their mismatching distance. -/
theorem exists_shiftDist_eq_min (r₁ r₂ : Fin L → α) :
    ∃ s : ℤ, s.natAbs ≤ L ∧ mismatchingDist r₁ r₂ = shiftDist r₁ r₂ s := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_inf' (s := Finset.Icc (-(L : ℤ)) L)
    (Finset.nonempty_Icc.mpr (by omega)) (shiftDist r₁ r₂)
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
  exact ⟨s, by omega, heq⟩

/-- For any two length-`L` reads over an alphabet with decidable equality, interchanging the
reads leaves their mismatching distance unchanged. -/
theorem mismatchingDist_comm (r₁ r₂ : Fin L → α) :
    mismatchingDist r₁ r₂ = mismatchingDist r₂ r₁ := by
  suffices ∀ a b : Fin L → α, mismatchingDist a b ≤ mismatchingDist b a from
    le_antisymm (this r₁ r₂) (this r₂ r₁)
  intro a b
  obtain ⟨s, hs, h⟩ := exists_shiftDist_eq_min b a
  rw [h, ← shiftDist_neg_swap b a s]
  exact mismatchingDist_le_shiftDist a b (-s) (by simpa using hs)

/-- For any two length-`L` reads over an alphabet with decidable equality, their mismatching
 distance is at most their ordinary Hamming distance, since zero is an admissible shift. -/
theorem mismatchingDist_le_hammingDist (r₁ r₂ : Fin L → α) :
    mismatchingDist r₁ r₂ ≤ hammingDist r₁ r₂ :=
  mismatchingDist_le_shiftDist r₁ r₂ 0 (Nat.zero_le _)

/-- For any length-`L` read over an alphabet with decidable equality, its mismatching distance
from itself is zero. -/
@[simp] theorem mismatchingDist_self (r : Fin L → α) : mismatchingDist r r = 0 :=
  Nat.eq_zero_of_le_zero ((mismatchingDist_le_hammingDist r r).trans_eq (hammingDist_self r))

/-- For any length-`L` reads over an alphabet with decidable equality, their mismatching distance
is zero if and only if the reads are equal, including when `L = 0`. -/
@[simp] theorem mismatchingDist_eq_zero {r₁ r₂ : Fin L → α} :
    mismatchingDist r₁ r₂ = 0 ↔ r₁ = r₂ := by
  constructor
  · intro h
    obtain ⟨s, _, heq⟩ := exists_shiftDist_eq_min r₁ r₂
    have hz : shiftDist r₁ r₂ s = 0 := heq.symm.trans h
    obtain rfl : s = 0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp hz).2
    exact hammingDist_eq_zero.mp hz
  · rintro rfl
    exact mismatchingDist_self _

/-- For a set `R` of length-`L` reads over an alphabet with decidable equality and a natural
threshold `d`, the Hamming-shifting graph joins exactly the distinct `a,b ∈ R` whose mismatching
distance is at most `d` (Liu and Li, Introduction). -/
def hammingShiftingGraph (d : ℕ) (R : Set (Fin L → α)) : SimpleGraph R where
  Adj a b := a ≠ b ∧ mismatchingDist a.val b.val ≤ d
  symm := ⟨fun a b h ↦ ⟨h.1.symm, (mismatchingDist_comm b.val a.val).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- For a set `R` of length-`L` reads over an alphabet with decidable equality and a natural
threshold `d`, the Hamming graph joins exactly the distinct `a,b ∈ R` whose unshifted Hamming
distance is at most `d`. -/
def hammingGraph (d : ℕ) (R : Set (Fin L → α)) : SimpleGraph R where
  Adj a b := a ≠ b ∧ hammingDist a.val b.val ≤ d
  symm := ⟨fun a b h ↦ ⟨h.1.symm, (hammingDist_comm b.val a.val).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- For every set `R` of length-`L` reads over an alphabet with decidable equality and every
natural threshold `d`, every Hamming edge is a Hamming-shifting edge on the same vertices. -/
theorem hammingGraph_le_hammingShiftingGraph (d : ℕ) (R : Set (Fin L → α)) :
    hammingGraph d R ≤ hammingShiftingGraph d R :=
  fun {a b} h ↦ ⟨h.1, (mismatchingDist_le_hammingDist a.val b.val).trans h.2⟩

/-- For a signed shift `s`, Liu and Li's compression weight charges three units per mismatch
on the overlap and one unit per unpaired offset position. -/
def compressionWeight (r₁ r₂ : Fin L → α) (s : ℤ) : ℕ :=
  3 * overlapMismatches r₁ r₂ s + s.natAbs

/-- At the same alignment the compression weight is at least the shifted distance. -/
theorem shiftDist_le_compressionWeight (r₁ r₂ : Fin L → α) (s : ℤ) :
    shiftDist r₁ r₂ s ≤ compressionWeight r₁ r₂ s := by
  unfold shiftDist compressionWeight
  omega

/-- Starts of length-`k` windows contained in the overlap at shift `s` whose aligned entries
agree at every position. For `k = 0` this includes both endpoints of the overlap. -/
def overlapAgreeingStarts (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) : Finset ℕ :=
  let agrees (p : ℕ) := if h : p < L - s.natAbs then
    r₁ ⟨p + s.toNat, by omega⟩ = r₂ ⟨p + (-s).toNat, by omega⟩ else False
  (Finset.range (L - s.natAbs + 1 - k)).filter fun i ↦ ∀ j : Fin k, agrees (i + j.val)

/-- Number of aligned length-`k` windows that agree throughout the overlap. -/
def overlapAgreeingKMers (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) : ℕ :=
  (overlapAgreeingStarts r₁ r₂ s k).card

/-- Number of aligned length-`k` windows in the overlap with at least one mismatch. -/
def overlapDifferingKMers (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) : ℕ :=
  ((Finset.range (L - s.natAbs + 1 - k)) \ overlapAgreeingStarts r₁ r₂ s k).card

private theorem agreeingStarts_subset (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) :
    overlapAgreeingStarts r₁ r₂ s k ⊆ Finset.range (L - s.natAbs + 1 - k) :=
  Finset.filter_subset _ _

/-- Agreeing and differing windows partition the possible starts, also when no window fits. -/
theorem overlapAgreeingKMers_add_overlapDifferingKMers (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) :
    overlapAgreeingKMers r₁ r₂ s k + overlapDifferingKMers r₁ r₂ s k = L - s.natAbs + 1 - k := by
  simpa [overlapAgreeingKMers, overlapDifferingKMers, add_comm] using
    Finset.card_sdiff_add_card_eq_card (agreeingStarts_subset r₁ r₂ s k)

private theorem agreeingStart_of_succ {r₁ r₂ : Fin L → α} {s : ℤ} {k i : ℕ}
    (hi : i ∈ overlapAgreeingStarts r₁ r₂ s (k + 1)) (d : ℕ) (hd : d ≤ 1) :
    i + d ∈ overlapAgreeingStarts r₁ r₂ s k := by
  simp only [overlapAgreeingStarts, Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨by omega, fun j ↦ ?_⟩
  simpa only [Nat.add_assoc] using hi.2 (⟨d + j.val, by omega⟩ : Fin (k + 1))

private theorem agreeingStarts_succ_subset (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) :
    overlapAgreeingStarts r₁ r₂ s (k + 1) ⊆ overlapAgreeingStarts r₁ r₂ s k :=
  fun _ hi ↦ agreeingStart_of_succ hi 0 (by decide)

/-- Increasing the window length loses at least one agreeing start if any remain:
the largest agreeing start cannot extend, since its suffix would give a larger start. -/
theorem overlapAgreeingKMers_succ_add_one_le (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ)
    (h : 0 < overlapAgreeingKMers r₁ r₂ s k) :
    overlapAgreeingKMers r₁ r₂ s (k + 1) + 1 ≤ overlapAgreeingKMers r₁ r₂ s k := by
  let A := overlapAgreeingStarts r₁ r₂ s k
  have hA : A.Nonempty := Finset.card_pos.mp h
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (agreeingStarts_succ_subset r₁ r₂ s k)).2
    ⟨A.max' hA, A.max'_mem hA, fun hext ↦ ?_⟩
  exact (Nat.not_succ_le_self _) (A.le_max' _ (agreeingStart_of_succ hext 1 le_rfl))

/-- For all naturals `L, k, s, t`, the expression from Liu and Li, Corollary 1, is
`(((L : ℝ) - k + 1 - (s + t)) / (L - k + 1 : ℝ)) ^ 2`, with subtraction in `ℝ`.
At `k = L + 1` the denominator vanishes and the expression is zero. -/
noncomputable def minimizerShareProb (L k s t : ℕ) : ℝ :=
  (((L : ℝ) - k + 1 - (s + t)) / (L - k + 1 : ℝ)) ^ 2

/-- For reads `r₁, r₂ : Fin L → α`, integer shift `s`, and window length `k : ℕ`, this is
`(((L : ℝ) - k + 1 - (|s| + t)) / (L - k + 1 : ℝ)) ^ 2`, with subtraction in `ℝ` and
`t = overlapDifferingKMers r₁ r₂ s k` (Liu and Li, Corollary 1). When `k > L - |s|` (no window
fits in the overlap) or `k = 0`, `t = 0`, so the expression reduces to
`(((L : ℝ) - k + 1 - |s|) / (L - k + 1 : ℝ)) ^ 2`, which can exceed `1` and equals `0` at
`k = L + 1` where the denominator vanishes. -/
noncomputable def readMinimizerShareProb (r₁ r₂ : Fin L → α) (s : ℤ) (k : ℕ) : ℝ :=
  minimizerShareProb L k s.natAbs (overlapDifferingKMers r₁ r₂ s k)

/-- For a nonempty window that fits in the overlap, the read-pair formula is the square of
the fraction of all read windows that agree at this alignment. -/
theorem readMinimizerShareProb_eq (r₁ r₂ : Fin L → α) (s : ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hfit : k ≤ L - s.natAbs) : readMinimizerShareProb r₁ r₂ s k =
      ((overlapAgreeingKMers r₁ r₂ s k : ℝ) / (L - k + 1 : ℝ)) ^ 2 := by
  have h := overlapAgreeingKMers_add_overlapDifferingKMers r₁ r₂ s k
  have hsum : overlapAgreeingKMers r₁ r₂ s k + overlapDifferingKMers r₁ r₂ s k +
      s.natAbs + k = L + 1 := by omega
  have hreal : (overlapAgreeingKMers r₁ r₂ s k : ℝ) + overlapDifferingKMers r₁ r₂ s k +
      s.natAbs + k = L + 1 := by exact_mod_cast hsum
  unfold readMinimizerShareProb minimizerShareProb
  congr 2
  linarith

private theorem slots_pos {L k : ℕ} (h : k ≤ L) : 0 < (L : ℝ) - k + 1 := by
  have hk : (k : ℝ) ≤ L := by exact_mod_cast h
  linarith

private theorem shared_nonneg {L k s t : ℕ} (hk : k ≤ L) (hb : s + t ≤ L - k + 1) :
    0 ≤ (L : ℝ) - k + 1 - (s + t) := by
  have h : (s : ℝ) + t ≤ ↑(L - k) + 1 := by exact_mod_cast hb
  rw [Nat.cast_sub hk] at h
  linarith

/-- For natural `L,k,s,t` with `1 ≤ k ≤ L` and `s+t ≤ L-k+1`, the modeled single-round sharing
probability lies between zero and one, inclusive. -/
theorem minimizerShareProb_bounds {L k s t : ℕ} (hk : 1 ≤ k ∧ k ≤ L) (h : s + t ≤ L - k + 1) :
    0 ≤ minimizerShareProb L k s t ∧ minimizerShareProb L k s t ≤ 1 := by
  have hd := slots_pos hk.2
  have hn := shared_nonneg hk.2 h
  refine ⟨sq_nonneg _, ?_⟩
  unfold minimizerShareProb
  calc
    _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (div_nonneg hn hd.le)
      ((div_le_one₀ hd).2 (sub_le_self _ (by positivity))) 2
    _ = 1 := one_pow _

/-- If `1 ≤ k₁ ≤ k₂ ≤ L`, `s+t₁ ≤ L-k₁+1`, `s+t₂ ≤ L-k₂+1`, and `t₁ ≤ t₂`, the modeled
sharing probability for `(k₂,t₂)` is at most that for `(k₁,t₁)`. The ordering of disrupted
window counts is a hypothesis: longer windows have fewer possible starting positions. -/
theorem minimizerShareProb_antitone {L k₁ k₂ s t₁ t₂ : ℕ} (hk : 1 ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ L)
    (h₁ : s + t₁ ≤ L - k₁ + 1) (h₂ : s + t₂ ≤ L - k₂ + 1) (ht : t₁ ≤ t₂) :
    minimizerShareProb L k₂ s t₂ ≤ minimizerShareProb L k₁ s t₁ := by
  obtain ⟨_, h₁₂, hk₂⟩ := hk
  have hk₁ := h₁₂.trans hk₂
  have hd₁ := slots_pos hk₁
  have hd₂ := slots_pos hk₂
  apply (sq_le_sq₀ (div_nonneg (shared_nonneg hk₂ h₂) hd₂.le)
    (div_nonneg (shared_nonneg hk₁ h₁) hd₁.le)).2
  rw [sub_div, div_self hd₂.ne', sub_div, div_self hd₁.ne']
  apply sub_le_sub_left
  apply div_le_div₀ (by positivity) (add_le_add_right (by exact_mod_cast ht) _) hd₂
  have h : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast h₁₂
  linarith

private theorem offset_add_differing_le (r₁ r₂ : Fin L → α) (s : ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hfit : k ≤ L - s.natAbs) :
    s.natAbs + overlapDifferingKMers r₁ r₂ s k ≤ L - k + 1 := by
  have h := overlapAgreeingKMers_add_overlapDifferingKMers r₁ r₂ s k
  omega

private theorem readMinimizerShareProb_succ_le (r₁ r₂ : Fin L → α) (s : ℤ) {k : ℕ}
    (hk : 1 ≤ k) (hfit : k + 1 ≤ L - s.natAbs) :
    readMinimizerShareProb r₁ r₂ s (k + 1) ≤ readMinimizerShareProb r₁ r₂ s k := by
  by_cases h : 0 < overlapAgreeingKMers r₁ r₂ s k
  · apply minimizerShareProb_antitone ⟨hk, by omega, by omega⟩
      (offset_add_differing_le r₁ r₂ s hk (by omega))
      (offset_add_differing_le r₁ r₂ s (by omega) hfit)
    have hdrop := overlapAgreeingKMers_succ_add_one_le r₁ r₂ s k h
    have h₁ := overlapAgreeingKMers_add_overlapDifferingKMers r₁ r₂ s k
    have h₂ := overlapAgreeingKMers_add_overlapDifferingKMers r₁ r₂ s (k + 1)
    omega
  · have hsub : overlapAgreeingKMers r₁ r₂ s (k + 1) ≤ overlapAgreeingKMers r₁ r₂ s k :=
      Finset.card_le_card (agreeingStarts_succ_subset r₁ r₂ s k)
    rw [readMinimizerShareProb_eq r₁ r₂ s (by omega) hfit,
      readMinimizerShareProb_eq r₁ r₂ s hk (by omega)]
    simp [show overlapAgreeingKMers r₁ r₂ s k = 0 by omega,
      show overlapAgreeingKMers r₁ r₂ s (k + 1) = 0 by omega]

/-- For a fixed read pair and shift, increasing a positive window length within the overlap
cannot increase the modeled sharing probability. -/
theorem readMinimizerShareProb_antitone (r₁ r₂ : Fin L → α) (s : ℤ) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (h₁₂ : k₁ ≤ k₂) (hfit : k₂ ≤ L - s.natAbs) :
    readMinimizerShareProb r₁ r₂ s k₂ ≤ readMinimizerShareProb r₁ r₂ s k₁ := by
  induction k₂, h₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (readMinimizerShareProb_succ_le r₁ r₂ s (hk₁.trans hk) hfit).trans (ih (by omega))

/-- The independent-round detection expression `1 - ∏ i, (1 - p i)` for `n` real-valued
single-round probabilities (Liu and Li, Proposition 1). -/
noncomputable def multiMinimizerDetectProb {n : ℕ} (p : Fin n → ℝ) : ℝ := 1 - ∏ i, (1 - p i)

open MeasureTheory ProbabilityTheory in
/-- On a probability space with measure `μ`, let `A i` be a measurable detection event for each
of `n` rounds. If the events are mutually independent, the probability of detection in at least
one round is `multiMinimizerDetectProb` applied to their real probabilities, converted to `ℝ≥0∞`.
This includes the empty family (`n = 0`), whose union has probability zero. -/
theorem measure_iUnion_eq_multiMinimizerDetectProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {A : Fin n → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A μ) :
    μ (⋃ i, A i) = ENNReal.ofReal (multiMinimizerDetectProb (fun i ↦ μ.real (A i))) := by
  have := hi.isProbabilityMeasure
  have hc : μ (⋂ i, (A i)ᶜ) = ∏ i, μ (A i)ᶜ := by
    apply ((iIndepSet_iff_iIndep _ _).mp hi).iIndepSets'.meas_iInter
    exact fun i ↦ (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  rw [← Set.compl_iUnion, prob_compl_eq_one_sub (.iUnion hm)] at hc
  have hr := congrArg ENNReal.toReal hc
  simp only [ENNReal.toReal_prod, prob_compl_eq_one_sub (hm _),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (⋃ i, A i))]
  congr 1
  simp only [multiMinimizerDetectProb, measureReal_def]
  linarith

/-- For probabilities `p i ∈ [0,1]` and a minimum index `j : Fin n` (`p j ≤ p i` for all `i`,
hence `n > 0` by the existence of `j`), independent-round detection is at least `1-(1-p j)^n`.
This is the non-strict form of Liu and Li's Proposition 1. -/
theorem multiMinimizerDetectProb_lower_bound {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (j : Fin n) (hj : ∀ i, p j ≤ p i) : 1 - (1 - p j) ^ n ≤ multiMinimizerDetectProb p := by
  apply sub_le_sub_left
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ sub_nonneg.mpr (hp i).2)
    (fun i _ ↦ sub_le_sub_left (hj i) 1)

/-- For `n` rounds on the same two reads at shift `s`, suppose each round's window length
satisfies `1 ≤ k i ≤ L - |s|`. A round `j` with `k i ≤ k j` for all `i` gives the lower bound
`1 - (1 - p j)^n`, where `p i = readMinimizerShareProb r₁ r₂ s (k i)`. -/
theorem multiMinimizerDetectProb_lower_bound_of_max_k (r₁ r₂ : Fin L → α) (s : ℤ)
    {n : ℕ} {k : Fin n → ℕ} (j : Fin n) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ L - s.natAbs)
    (hkmax : ∀ i, k i ≤ k j) :
    1 - (1 - readMinimizerShareProb r₁ r₂ s (k j)) ^ n ≤
      multiMinimizerDetectProb (fun i ↦ readMinimizerShareProb r₁ r₂ s (k i)) := by
  refine multiMinimizerDetectProb_lower_bound (fun i ↦ readMinimizerShareProb r₁ r₂ s (k i)) ?_ j
    (fun i ↦ readMinimizerShareProb_antitone r₁ r₂ s (hk i).1 (hkmax i) (hk j).2)
  intro i
  exact minimizerShareProb_bounds ⟨(hk i).1, (hk i).2.trans (Nat.sub_le ..)⟩
    (offset_add_differing_le r₁ r₂ s (hk i).1 (hk i).2)

/-- Free-parameter `(k, t)` variant: for `1 ≤ k i ≤ L` and `s + t i ≤ L - k i + 1` in every
round, a round `j` maximizing both parameters gives the lower bound `1 - (1 - p j)^n` for
`p i = minimizerShareProb L (k i) s (t i)`. -/
theorem multiMinimizerDetectProb_lower_bound_of_max_k_t {n L s : ℕ} {k t : Fin n → ℕ} (j : Fin n)
    (hk : ∀ i, 1 ≤ k i ∧ k i ≤ L) (hb : ∀ i, s + t i ≤ L - k i + 1)
    (hkmax : ∀ i, k i ≤ k j) (htmax : ∀ i, t i ≤ t j) :
    1 - (1 - minimizerShareProb L (k j) s (t j)) ^ n ≤
      multiMinimizerDetectProb (fun i ↦ minimizerShareProb L (k i) s (t i)) := by
  apply multiMinimizerDetectProb_lower_bound _ (fun i ↦ minimizerShareProb_bounds (hk i) (hb i)) j
  intro i
  exact minimizerShareProb_antitone ⟨(hk i).1, hkmax i, (hk j).2⟩ (hb i) (hb j) (htmax i)

/-- For probabilities `p i ∈ [0,1]` and a minimum index `j : Fin n` (so `n > 0` and `p j ≤ p i`
for every `i`), if some `p i > p j`, independent-round detection is strictly above `1-(1-p j)^n`.
This also holds when one of the rounds detects with probability one. -/
theorem multiMinimizerDetectProb_strict {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (j : Fin n) (hj : ∀ i, p j ≤ p i) (hgt : ∃ i, p j < p i) :
    1 - (1 - p j) ^ n < multiMinimizerDetectProb p := by
  obtain ⟨i, hi⟩ := hgt
  apply sub_lt_sub_left
  have hj' : 0 < 1 - p j := sub_pos.mpr (hi.trans_le (hp i).2)
  by_cases h : ∃ a, p a = 1
  · obtain ⟨a, ha⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (sub_eq_zero.mpr ha.symm)]
    exact pow_pos hj' _
  · have hpos (a : Fin n) : 0 < 1 - p a :=
      sub_pos.mpr (lt_of_le_of_ne (hp a).2 (fun he ↦ h ⟨a, he⟩))
    simpa using Finset.prod_lt_prod₀ (s := Finset.univ) (fun a _ ↦ hpos a)
      (fun a _ ↦ sub_le_sub_left (hj a) 1) ⟨i, Finset.mem_univ i, sub_lt_sub_left hi 1⟩

/-- For probabilities `p i ∈ [0,1]` and a minimum index `j : Fin n` (so `n > 0` and `p j ≤ p i`
for every `i`), independent-round detection equals `1-(1-p j)^n` if and only if every `p i = p j`.
This includes `p j = 1`, when the minimum condition forces all probabilities to be one. -/
theorem multiMinimizerDetectProb_eq_iff {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (j : Fin n) (hj : ∀ i, p j ≤ p i) :
    multiMinimizerDetectProb p = 1 - (1 - p j) ^ n ↔ ∀ i, p i = p j := by
  constructor
  · intro he i
    by_contra hne
    have hlt := multiMinimizerDetectProb_strict p hp j hj ⟨i, lt_of_le_of_ne (hj i) (Ne.symm hne)⟩
    exact (ne_of_lt hlt) he.symm
  · intro h
    unfold multiMinimizerDetectProb
    exact congrArg (1 - ·) ((Finset.prod_congr rfl (fun i _ ↦ congrArg (1 - ·) (h i))).trans
      (by simp))

/-- For twenty rounds and minimum probability `3/20`, the bound `1-(1-3/20)^20` is strictly
greater than `961/1000` (Liu and Li, numerical example following Proposition 1). -/
theorem numerical_detection_bound : (961 : ℝ) / 1000 < 1 - (1 - 3 / 20) ^ 20 := by norm_num

end Cslib.Bioinformatics.Assembly.HammingShiftingGraph
