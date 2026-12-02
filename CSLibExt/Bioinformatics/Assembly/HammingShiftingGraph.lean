/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.InformationTheory.Hamming

/-!
# Hamming-shifting graphs and multi-minimizer edge detection

In the graph of Liu and Li, shifting the second read by `s` charges for `|s|` unpaired bases
and for disagreements on the overlap. Taking the best alignment gives an undirected graph on
any set of equal-length reads. Edge labels and duplicate counts are not part of the simple graph.

The single-round formula is a model, not a theorem about an arbitrary minimizer algorithm.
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

/-- For length-`L` reads over an alphabet with decidable equality, the mismatching distance is the
least shifted distance over `-L ≤ s ≤ L`. At either full shift the overlap is empty and the cost
is `L`; for `L = 0` the only shift is zero. -/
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

/-- For natural numbers `m` of overlapping mismatches and `o` of offset bases, the compression
edge weight of Liu and Li is `3 * m + o`, not the mismatching distance `m + o`. -/
def compressionWeight (m o : ℕ) : ℕ := 3 * m + o

/-- For natural `L,k,s,t`, the single-round model of Liu and Li (Hypothesis 1 and Corollary 1)
is `((L-k+1-(s+t))/(L-k+1))²` in real arithmetic. Its intended domain is `1 ≤ k ≤ L` and
`s+t ≤ L-k+1`: of the `L-k+1` windows, `s+t` are offset or disrupted. -/
noncomputable def minimizerShareProb (L k s t : ℕ) : ℝ :=
  (((L : ℝ) - k + 1 - (s + t)) / (L - k + 1 : ℝ)) ^ 2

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

/-- For `n` rounds and real values `p i`, return `1 - ∏ i, (1 - p i)`. When the rounds are
independent and `p i ∈ [0,1]` are their detection probabilities, this models detection in at least
one round (Liu and Li, Proposition 1). Zero rounds give zero. -/
noncomputable def multiMinimizerDetectProb {n : ℕ} (p : Fin n → ℝ) : ℝ := 1 - ∏ i, (1 - p i)

/-- For probabilities `p i ∈ [0,1]` and a minimum index `j : Fin n` (`p j ≤ p i` for all `i`,
hence `n > 0` by the existence of `j`), independent-round detection is at least `1-(1-p j)^n`.
This is the non-strict form of Liu and Li's Proposition 1. -/
theorem multiMinimizerDetectProb_lower_bound {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (j : Fin n) (hj : ∀ i, p j ≤ p i) : 1 - (1 - p j) ^ n ≤ multiMinimizerDetectProb p := by
  apply sub_le_sub_left
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ sub_nonneg.mpr (hp i).2)
    (fun i _ ↦ sub_le_sub_left (hj i) 1)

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
