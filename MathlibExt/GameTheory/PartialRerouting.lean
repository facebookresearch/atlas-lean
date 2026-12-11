/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Best rerouting gain for a limited volume of traffic -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PartialRerouting

open Finset

/-- **A mass-limited move at frozen latencies.** For the first $n$ routes, $f_i$ is their
current mass and $x_i$ is the volume shifted from route $i$ to a shortest route. Each shifted
volume lies between zero and $f_i$, and the aggregate cannot exceed the budget $b$. A route
of minimum latency may be included, with zero saving from moving its traffic.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.1.6 and Lemma 8.1.7, p. 152,
compare two flows using latencies evaluated at the original one. The mass constraint and
rerouting to a shortest route are the model defined here. -/
def Feasible (n : ℕ) (f : ℕ → ℝ) (b : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ i < n, 0 ≤ x i ∧ x i ≤ f i) ∧ (∑ i ∈ range n, x i) ≤ b

private theorem marginal {n : ℕ} {f e : ℕ → ℝ} {b : ℝ} (hf : ∀ i, 0 ≤ f i)
    (he : Antitone e) (hb : 0 ≤ b) (cap : b ≤ ∑ i ∈ range n, f i) :
    ∃ (t : ℝ) (x : ℕ → ℝ), e n ≤ t ∧ (∑ i ∈ range n, x i) = b ∧ ∀ i < n,
      0 ≤ x i ∧ x i ≤ f i ∧ (t < e i → x i = f i) ∧ (e i < t → x i = 0) := by
  induction n generalizing b with
  | zero =>
    refine ⟨e 0, fun _ => 0, le_rfl, ?_, by simp⟩; simp at cap; simp [le_antisymm cap hb]
  | succ n ih =>
    let C := ∑ i ∈ range n, f i
    have extend (x : ℕ → ℝ) (v : ℝ) :
        (∑ i ∈ range (n + 1), (if i=n then v else x i)) = (∑ i ∈ range n, x i) + v := by
      rw [sum_range_succ]; simp only [↓reduceIte]; congr 1
      apply sum_congr rfl; intro i hi
      simp [Nat.ne_of_lt (mem_range.mp hi)]
    by_cases small : b ≤ C
    · obtain ⟨t, x, order, vol, matchx⟩ := ih hb small
      refine ⟨t, fun i => if i=n then 0 else x i, (he (Nat.le_succ n)).trans order, ?_, ?_⟩
      · rw [extend, vol, add_zero]
      · intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
        · simpa [Nat.ne_of_lt lt] using matchx i lt
        · simp [hf i, not_lt.mpr order]
    · have rem : 0 ≤ b - C := by linarith
      have last : b - C ≤ f n := by rw [sum_range_succ] at cap; dsimp [C]; linarith
      refine ⟨e n, fun i => if i=n then b - C else f i, he (Nat.le_succ n), ?_, ?_⟩
      · rw [extend]; dsimp [C]; ring
      · intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
        · have le := he lt.le; simp [Nat.ne_of_lt lt, hf i, not_lt.mpr le]
        · simp [rem, last]

/-- **Threshold certificate for a partial rerouting.** Write $e_i$ for a route's time in
excess of the shortest travel time at the original flow, keeping those times fixed. For any
nonnegative shadow price $t$, the total saving of every feasible rerouting is bounded by
$tb+\sum_i f_i\max(0,e_i-t)$. The bound also applies at ties and for an unused route.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 8.1.7, p. 152, gives a fixed-latency
comparison at equilibrium. The upper bound for a budget on the amount moved, away from
equilibrium as well, is proved here. -/
theorem upper_bound {n : ℕ} {f e x : ℕ → ℝ} {b t : ℝ} (ht : 0 ≤ t) (hx : Feasible n f b x) :
    (∑ i ∈ range n, x i * e i) ≤ t * b + ∑ i ∈ range n, f i * max 0 (e i - t) := by
  have h (i : ℕ) (hi : i ∈ range n) : x i * e i ≤ t * x i + f i * max 0 (e i - t) := by
    obtain ⟨pos, cap⟩ := hx.1 i (mem_range.mp hi)
    rcases le_total (e i) t with le|le
    · rw [max_eq_left (sub_nonpos.mpr le)]; nlinarith [mul_nonneg pos (sub_nonneg.mpr le)]
    · rw [max_eq_right (sub_nonneg.mpr le)]; nlinarith [mul_nonneg (sub_nonneg.mpr cap)
          (sub_nonneg.mpr le)]
  have k := sum_le_sum h; rw [sum_add_distrib,← mul_sum] at k
  linarith [mul_le_mul_of_nonneg_left hx.2 ht]

/-- **Largest saving under a mass limit.** Order finitely many routes by nonincreasing excess
time, with nonnegative route masses and nonnegative excesses. For any budget from zero to
the entire mass, some threshold $t≥0$ makes the upper certificate exact. An optimizer shifts
all the available mass above the threshold, none below it, and enough at equality to meet
the budget. This optimizes fixed-latency savings, not the costs after congestion changes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 8.1.6 and Lemma 8.1.7, p. 152, use
latencies fixed at the first flow. The optimizing partial move and tight threshold bound are
proved here, including budgets that end partway through a group of tied routes. -/
theorem optimal_move (n : ℕ) (f e : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (he : Antitone e)
    (hn : ∀ i, 0 ≤ e i) (b : ℝ) (hb : 0 ≤ b) (cap : b ≤ ∑ i ∈ range n, f i) :
    ∃ (t : ℝ) (x : ℕ → ℝ), 0 ≤ t ∧ Feasible n f b x ∧ (∑ i ∈ range n, x i) = b ∧
      (∀ i < n, (t < e i → x i = f i) ∧ (e i < t → x i = 0)) ∧
      (∑ i ∈ range n, x i * e i) = t * b + ∑ i ∈ range n, f i * max 0 (e i - t) ∧
      IsGreatest {v : ℝ | ∃ y, Feasible n f b y ∧ v = ∑ i ∈ range n, y i * e i}
        (∑ i ∈ range n, x i * e i) := by
  obtain ⟨t, x, order, vol, h⟩ := marginal hf he hb cap
  have pos := (hn n).trans order
  have feas : Feasible n f b x := ⟨fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩, vol.le⟩
  have attain : (∑ i ∈ range n, x i * e i) = t * b + ∑ i ∈ range n, f i * max 0 (e i - t) := by
    rw [← vol, mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i hi
    obtain ⟨_, _, full, none⟩ := h i (mem_range.mp hi)
    rcases lt_trichotomy (e i) t with a|a|a
    · rw [none a, max_eq_left (sub_nonpos.mpr a.le)]; ring
    · rw [a, sub_self, max_self]; ring
    · rw [full a, max_eq_right (sub_nonneg.mpr a.le)]; ring
  refine ⟨t, x, pos, feas, vol, fun i hi => (h i hi).2.2, attain,⟨⟨x, feas, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩; rw [attain]; exact upper_bound pos hy

end MathlibExt.GameTheory.PartialRerouting
