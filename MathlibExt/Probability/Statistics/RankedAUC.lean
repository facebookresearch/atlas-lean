/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MannWhitneyAUC
public import Mathlib.Data.Finset.Sort
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected ROC area of a ranking under a finite posterior

A permutation lists the vertices best first. The positive set is a random nonempty proper
subset of the vertices. The law is already conditional on the observed data; membership events
need not be independent. No graph structure or connectivity assumption is needed.

N. Alexeev et al., *Markov chain Monte Carlo for active module identification problem*,
BMC Bioinformatics 21 (2020), 261, Lemma 1 and Appendix S1, doi:10.1186/s12859-020-03572-9.
-/

@[expose] public noncomputable section

open Finset

namespace ProbabilityTheory.RankedAUC

/-- Admissible positive sets: a ROC curve requires both positive and negative cases. -/
abbrev Sample (n : ℕ) := {s : Finset (Fin n) // 0 < s.card ∧ s.card < n}

/-- Trapezoidal empirical ROC area of a ranking `r` (best first) against a positive set `s`.
The score is minus the position, so earlier positions have strictly higher scores. -/
def area {n : ℕ} (r : Equiv.Perm (Fin n)) (s : Sample n) : ℝ :=
  let t := s.val.map r.symm.toEmbedding
  empiricalAUC (fun i => -((t.orderEmbOfFin rfl i).val : ℝ))
    (fun j => -((tᶜ.orderEmbOfFin rfl j).val : ℝ))

private theorem auc_positions {n : ℕ} (t : Finset (Fin n)) (hm : 0 < t.card) (hn : t.card < n) :
    empiricalAUC (fun i => -((t.orderEmbOfFin rfl i).val : ℝ))
        (fun j => -((tᶜ.orderEmbOfFin rfl j).val : ℝ)) =
      (∑ i ∈ t, ∑ j ∈ tᶜ, if i < j then (1 : ℝ) else 0) / (t.card * (n - t.card : ℝ)) := by
  have hc : (tᶜ.card : ℝ) = n - t.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub hn.le]
  rw [empiricalAUC_eq_mannWhitneyU hm (by simpa [card_compl] using Nat.sub_pos_of_lt hn), hc]
  congr 1
  unfold mannWhitneyU
  conv_rhs =>
    lhs
    rw [← t.map_orderEmbOfFin_univ rfl]
  rw [sum_map]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← tᶜ.map_orderEmbOfFin_univ rfl, sum_map]
  refine sum_congr rfl fun j _ => ?_
  have hne : tᶜ.orderEmbOfFin rfl j ≠ t.orderEmbOfFin rfl i := by
    intro h
    exact (mem_compl.mp (tᶜ.orderEmbOfFin_mem rfl j)) (h ▸ t.orderEmbOfFin_mem rfl i)
  have hv := Fin.val_ne_of_ne hne
  simp only [neg_lt_neg_iff, Nat.cast_lt, neg_inj, Nat.cast_inj, hv, ite_false]
  rfl

/-- The ROC area is the fraction of all positive-negative pairs in which the positive vertex
precedes the negative vertex. Here `t` is the set of positive positions. Bijection of ranks rules
out ties between distinct vertices. -/
theorem area_eq_pair_fraction {n : ℕ} (r : Equiv.Perm (Fin n)) (s : Sample n) :
    let t := s.val.map r.symm.toEmbedding
    area r s = (∑ i ∈ t, ∑ j ∈ tᶜ, if i < j then (1 : ℝ) else 0) /
      (s.val.card * (n - s.val.card : ℝ)) := by
  dsimp only [area]
  simpa only [card_map] using auc_positions (s.val.map r.symm.toEmbedding)
    (by simpa only [card_map] using s.property.1) (by simpa only [card_map] using s.property.2)

private theorem within_pairs {n : ℕ} (t : Finset (Fin n)) :
    2 * (∑ i ∈ t, ∑ j ∈ t, if i < j then (1 : ℝ) else 0) = t.card * (t.card - 1 : ℝ) := by
  let k (i j : Fin n) : ℝ := if i < j then 1 else 0
  have split (i j : Fin n) : k i j + k j i = 1 - (if j = i then 1 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [k, h, h.not_gt, h.ne']
    · simp [k]
    · simp [k, h, h.not_gt, h.ne]
  change 2 * (∑ i ∈ t, ∑ j ∈ t, k i j) = _
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, split, sum_sub_distrib]
  simp [mul_sub]

private theorem across_pairs {n : ℕ} (t : Finset (Fin n)) :
    (∑ i ∈ t, ∑ j ∈ tᶜ, if i < j then (1 : ℝ) else 0) =
      t.card * (n - t.card : ℝ) - ((∑ i ∈ t, ((i.val : ℝ) + 1)) -
        t.card * (t.card + 1 : ℝ) / 2) := by
  have allAfter (i : Fin n) : (∑ j, if i < j then (1 : ℝ) else 0) = n - (i.val + 1 : ℝ) := by
    rw [sum_boole, show univ.filter (i < ·) = Ioi i by ext; simp, Fin.card_Ioi]
    have h : n - 1 - i.val + (i.val + 1) = n := by omega
    exact sub_eq_of_eq_add (by exact_mod_cast h.symm) |>.symm
  have partition := sum_congr (s₁ := t) rfl fun i _ =>
    (sum_add_sum_compl t (fun j => if i < j then (1 : ℝ) else 0)).trans (allAfter i)
  rw [sum_add_distrib, sum_sub_distrib] at partition
  simp only [sum_const, nsmul_eq_mul] at partition
  linarith only [partition, within_pairs t]

/-- Deterministic rank-sum formula. The permutation gives a zero-based position `i`, so
`i.val + 1` is the rank of vertex `r i` in the paper's one-based convention. -/
theorem area_eq_rank_sum {n : ℕ} (r : Equiv.Perm (Fin n)) (s : Sample n) :
    area r s = 1 - ((∑ i, if r i ∈ s.val then (i.val : ℝ) + 1 else 0) -
      s.val.card * (s.val.card + 1 : ℝ) / 2) / (s.val.card * (n - s.val.card : ℝ)) := by
  let t := s.val.map r.symm.toEmbedding
  have hs : univ.filter (fun i => r i ∈ s.val) = t := by ext; simp [t, mem_map_equiv]
  rw [area_eq_pair_fraction, across_pairs, ← sum_filter, hs, card_map, sub_div]
  have hd : (s.val.card : ℝ) * (n - s.val.card) ≠ 0 := by
    have hm : (0 : ℝ) < s.val.card := by exact_mod_cast s.property.1
    have hn : (s.val.card : ℝ) < n := by exact_mod_cast s.property.2
    positivity
  rw [div_self hd]

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Expected ROC area under a finite posterior on outcomes `ω` with positive sets `S ω`.
The standard simplex supplies nonnegative masses summing to one. -/
def expected (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n) (r : Equiv.Perm (Fin n)) : ℝ :=
  ∑ ω, μ.weights ω * area r (S ω)

/-- Posterior probability of membership of a vertex. -/
def membership (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n) (v : Fin n) : ℝ :=
  ∑ ω, if v ∈ (S ω).val then μ.weights ω else 0

/-- The posterior membership weight for random set sizes: each membership event is weighted
by the reciprocal number of positive-negative pairs in its own outcome. -/
def weightedMembership (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n) (v : Fin n) : ℝ :=
  ∑ ω, (if v ∈ (S ω).val then μ.weights ω else 0) /
    ((S ω).val.card * (n - (S ω).val.card : ℝ))

/-- Posterior probability of a positive set having cardinality `m`. -/
def sizeMass (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n) (m : ℕ) : ℝ :=
  ∑ ω with (S ω).val.card = m, μ.weights ω

/-- Membership probability conditional on cardinality `m`, taken as zero when that stratum
has probability zero. Only its product with `sizeMass` enters the expectation. -/
def membershipGivenSize (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n) (m : ℕ) (v : Fin n) : ℝ :=
  (∑ ω with (S ω).val.card = m, if v ∈ (S ω).val then μ.weights ω else 0) / sizeMass μ S m

private theorem mass_mul_conditional (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    (m : ℕ) (v : Fin n) : sizeMass μ S m * membershipGivenSize μ S m v =
      ∑ ω with (S ω).val.card = m, if v ∈ (S ω).val then μ.weights ω else 0 := by
  unfold membershipGivenSize
  by_cases h : sizeMass μ S m = 0
  · have hw := (sum_eq_zero_iff_of_nonneg (fun ω _ => μ.weights_nonneg ω)).mp
      (show (∑ ω with (S ω).val.card = m, μ.weights ω) = 0 from h)
    rw [h, zero_mul]
    exact (sum_eq_zero fun ω hω => by simp [hw ω hω]).symm
  field_simp

/-- The outcome-wise weight is the sum over admissible sizes `1 ≤ m < n` of the size
probability times conditional membership probability, divided by `m * (n - m)`. -/
theorem weightedMembership_eq_sum_sizes (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    (v : Fin n) : weightedMembership μ S v = ∑ m ∈ Ico 1 n,
      sizeMass μ S m * membershipGivenSize μ S m v / (m * (n - m : ℝ)) := by
  unfold weightedMembership
  rw [← sum_fiberwise_of_maps_to (g := fun ω => (S ω).val.card) (t := Ico 1 n)
    (fun ω _ => mem_Ico.mpr (S ω).property)]
  refine sum_congr rfl fun m _ => ?_
  rw [mass_mul_conditional, sum_div]
  exact sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2]

private theorem weighted_area {n : ℕ} (r : Equiv.Perm (Fin n)) (s : Sample n) (w : ℝ) :
    w * area r s = w - (∑ i, ((i.val : ℝ) + 1) *
      ((if r i ∈ s.val then w else 0) / (s.val.card * (n - s.val.card : ℝ)))) +
      w * ((s.val.card + 1 : ℝ) / (2 * (n - s.val.card : ℝ))) := by
  have hm : (s.val.card : ℝ) ≠ 0 := by exact_mod_cast s.property.1.ne'
  have hn : (n : ℝ) - s.val.card ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast s.property.2.ne')
  have hr : (∑ i, ((i.val : ℝ) + 1) *
      ((if r i ∈ s.val then w else 0) / (s.val.card * (n - s.val.card : ℝ)))) =
      (∑ i, if r i ∈ s.val then (i.val : ℝ) + 1 else 0) * w /
        (s.val.card * (n - s.val.card : ℝ)) := by
    rw [sum_mul, sum_div]
    exact sum_congr rfl fun i _ => by by_cases h : r i ∈ s.val <;> simp [h, mul_div_assoc]
  rw [hr, area_eq_rank_sum]
  field_simp
  ring

/-- With random cardinality the rank sum uses weighted membership, and the correction term
is the expectation of `(m + 1) / (2 * (n - m))`, not a ratio of expectations. -/
theorem expected_eq_weighted_rank_sum (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    (r : Equiv.Perm (Fin n)) :
    expected μ S r = 1 - (∑ i, ((i.val : ℝ) + 1) * weightedMembership μ S (r i)) +
      ∑ ω, μ.weights ω * (((S ω).val.card + 1 : ℝ) / (2 * (n - (S ω).val.card : ℝ))) := by
  unfold expected weightedMembership
  simp_rw [weighted_area, mul_sum]
  rw [sum_add_distrib, sum_sub_distrib, μ.total_of_fintype, sum_comm]

/-- Lemma 1 of Alexeev et al.: if every positive-mass outcome has cardinality `m`,
ordinary posterior membership probabilities suffice. -/
theorem expected_eq_rank_sum_of_fixed_size (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    (r : Equiv.Perm (Fin n)) {m : ℕ} (h : ∀ ω, μ.weights ω ≠ 0 → (S ω).val.card = m) :
    expected μ S r = 1 - ((∑ i, ((i.val : ℝ) + 1) * membership μ S (r i)) -
      m * (m + 1 : ℝ) / 2) / (m * (n - m : ℝ)) := by
  let d : ℝ := m * (n - m : ℝ)
  let c : ℝ := m * (m + 1 : ℝ) / 2
  have term (ω : Ω) : μ.weights ω * area r (S ω) = μ.weights ω -
      ((∑ i, ((i.val : ℝ) + 1) * (if r i ∈ (S ω).val then μ.weights ω else 0)) -
        μ.weights ω * c) / d := by
    by_cases hw : μ.weights ω = 0
    · simp [hw]
    rw [area_eq_rank_sum, h ω hw]
    have e : (∑ i, ((i.val : ℝ) + 1) * (if r i ∈ (S ω).val then μ.weights ω else 0)) =
        μ.weights ω * (∑ i, if r i ∈ (S ω).val then (i.val : ℝ) + 1 else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by by_cases hi : r i ∈ (S ω).val <;> simp [hi, mul_comm]
    rw [e]
    dsimp [c, d]
    ring
  unfold expected membership
  simp_rw [term, mul_sum]
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, ← sum_mul, μ.total_of_fintype, one_mul, sum_comm]

private theorem sorted_rank_sum_le (g : Fin n → ℝ) {s : Equiv.Perm (Fin n)}
    (hs : Antitone (g ∘ s)) (r : Equiv.Perm (Fin n)) :
    (∑ i, ((i.val : ℝ) + 1) * g (s i)) ≤ ∑ i, ((i.val : ℝ) + 1) * g (r i) := by
  have ht : Monotone (fun i : Fin n => (i.val : ℝ) + 1) := by
    intro i j hij
    have hv : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    linarith
  simpa [Function.comp_def] using
    (ht.antivary hs).sum_mul_le_sum_mul_comp_perm (σ := r.trans s.symm)

/-- Every ranking in decreasing weighted membership order maximizes expected ROC area,
including every way to break ties. -/
theorem expected_le_of_weighted_sorted (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    {s : Equiv.Perm (Fin n)} (hs : Antitone (weightedMembership μ S ∘ s))
    (r : Equiv.Perm (Fin n)) : expected μ S r ≤ expected μ S s := by
  rw [expected_eq_weighted_rank_sum, expected_eq_weighted_rank_sum]
  gcongr 1
  exact sub_le_sub_left (sorted_rank_sum_le _ hs r) _

/-- At fixed cardinality every ranking in decreasing ordinary membership probability order
maximizes expected ROC area. -/
theorem expected_le_of_sorted_of_fixed_size (μ : Convexity.StdSimplex ℝ Ω) (S : Ω → Sample n)
    {m : ℕ} (h : ∀ ω, μ.weights ω ≠ 0 → (S ω).val.card = m) {s : Equiv.Perm (Fin n)}
    (hs : Antitone (membership μ S ∘ s)) (r : Equiv.Perm (Fin n)) :
    expected μ S r ≤ expected μ S s := by
  obtain ⟨ω, hω⟩ := μ.support_weights_nonempty
  have hn : m < n := h ω (Finsupp.mem_support_iff.mp hω) ▸ (S ω).property.2
  rw [expected_eq_rank_sum_of_fixed_size μ S r h, expected_eq_rank_sum_of_fixed_size μ S s h]
  have hd : 0 ≤ (m : ℝ) * (n - m) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hn.le))
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (sub_le_sub_right (sorted_rank_sum_le _ hs r) _) hd) _

end ProbabilityTheory.RankedAUC
