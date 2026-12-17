/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.WeightedMajority
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Mistakes on intervals for thresholded weighted majority

Binary voting uses the current weights throughout the history, without resetting at the beginning
of the comparison interval. An incorrect expert is protected from a further cut while its weight
is strictly below one quarter of the current average weight.
-/

@[expose] public section

namespace Cslib.MachineLearning.IntervalMajority

open Finset WeightedMajority

variable {n : ℕ}

/-- **Thresholded halving after binary expert advice.**
With $n>0$ experts, let $W$ be their total weight before the outcome is observed. Halve the
weight of each expert whose binary prediction was wrong and whose weight is at least $W/(4n)$;
leave all other weights unchanged. Eligibility for every update uses the same old total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.4, p. 331, specifies the binary voting and update rules, starting
from unit weights, and asks for an interval guarantee. The update function on weight vectors
is defined here. -/
noncomputable def step (w : Fin n → ℝ) (r : Round n) (i : Fin n) : ℝ :=
  if r.1 i ≠ r.2 ∧ total w ≤ 4 * (n : ℝ) * w i then w i / 2 else w i

/-- **An uninterrupted run of thresholded weighted-majority prediction.**
For $n>0$ experts, start at the supplied nonnegative real weights. At each binary round take
the heavier vote, choosing true in a tie. Count disagreement with the outcome as one mistake,
then apply thresholded halving. The outputs are the mistake count and the final weight vector.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.4, p. 331, specifies a run from unit weights and asks for a bound
on mistakes over intervals. This recursion from an arbitrary initial vector is defined here. -/
noncomputable def run : List (Round n) → (Fin n → ℝ) → ℕ × (Fin n → ℝ)
  | [], w => (0, w)
  | r :: rs, w =>
    let tail := run rs (step w r)
    ((if predict w r.1 = r.2 then 0 else 1) + tail.1, tail.2)

private theorem step_pos (w : Fin n → ℝ) (hp : ∀ i, 0 < w i) (r : Round n) (i : Fin n) :
    0 < step w r i := by unfold step; split <;> linarith [hp i]

private theorem dec_total (w : Fin n → ℝ) (hp : ∀ i, 0 < w i) (r : Round n) :
    total (step w r) ≤ total w := by
  apply sum_le_sum; intro i _; unfold step; split <;> linarith [hp i]

private theorem contraction (w : Fin n → ℝ) (hp : ∀ i, 0 < w i) (r : Round n)
    (hn : 0 < n) (hm : predict w r.1 ≠ r.2) : 8 * total (step w r) ≤ 7 * total w := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have tot : 0 ≤ total w := sum_nonneg fun i _ => (hp i).le
  have add (i : Fin n) : step w r i ≤ update (1/2 : ℝ) w r i + total w / (8 * n) := by
    by_cases good : r.1 i = r.2
    · simpa [step, update, good] using (div_nonneg tot (by positivity : 0 ≤ 8 * (n : ℝ)))
    · by_cases h : total w ≤ 4 * (n : ℝ) * w i
      · simp [step, update, good, h]; linarith [div_nonneg tot (by positivity : 0 ≤ 8 * (n : ℝ))]
      · simp only [step, good, h, and_false, ↓reduceIte, update]
        have sm : w i / 2 ≤ total w / (8 * n) := by
          apply (le_div_iff₀ (by positivity)).mpr; nlinarith [lt_of_not_ge h]
        linarith
  have sum := sum_le_sum (s := univ) fun i _ => add i
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at sum
  have extra : (n : ℝ) * (total w / (8 * n)) = total w / 8 := by field_simp
  rw [extra] at sum
  change total (step w r) ≤ total (update (1/2 : ℝ) w r) + total w / 8 at sum
  linarith [total_update_of_mistake (β := (1/2 : ℝ)) (by norm_num) hm]

private def FloorOK (w : Fin n → ℝ) : Prop := ∀ i, total w ≤ 8 * (n : ℝ) * w i

private theorem floor_step {w : Fin n → ℝ} (pos : ∀ i, 0 < w i) (hw : FloorOK w)
    (r : Round n) : FloorOK (step w r) := by
  intro i; have t := dec_total w pos r
  by_cases h : r.1 i ≠ r.2 ∧ total w ≤ 4 * (n : ℝ) * w i
  · rw [show step w r i = w i / 2 by simp [step, h]]; nlinarith only [t, h.2]
  · rw [show step w r i = w i by simp [step, h]]; exact t.trans (hw i)

private theorem invariant (rs : List (Round n)) (w : Fin n → ℝ) (hp : ∀ i, 0 < w i)
    (hk : FloorOK w) : (∀ i, 0 < (run rs w).2 i) ∧ FloorOK (run rs w).2 := by
  induction rs generalizing w with
  | nil => exact ⟨hp, hk⟩
  | cons r rs ih => exact ih _ (step_pos w hp r) (floor_step hp hk r)

private theorem upper (hn : 0 < n) (rs : List (Round n)) (w : Fin n → ℝ) (hp : ∀ i, 0 < w i) :
    (8/7 : ℝ) ^ (run rs w).1 * total (run rs w).2 ≤ total w := by
  induction rs generalizing w with
  | nil => simp [run]
  | cons r rs ih =>
    specialize ih _ (step_pos w hp r); by_cases h : predict w r.1 = r.2
    · simpa [run, h] using ih.trans (dec_total w hp r)
    · simp only [run, h, ↓reduceIte, pow_add, pow_one, mul_assoc]
      linarith [contraction w hp r hn h]

private theorem lower (rs : List (Round n)) (w : Fin n → ℝ) (hp : ∀ i, 0 < w i) (i : Fin n) :
    w i ≤ (2 : ℝ) ^ expertMistakes i rs * (run rs w).2 i := by
  induction rs generalizing w with
  | nil => simp [run, expertMistakes]
  | cons r rs ih =>
    specialize ih _ (step_pos w hp r)
    by_cases h : r.1 i = r.2
    · simpa [expertMistakes, run, h, step] using ih
    · have cut : w i ≤ 2 * step w r i := by unfold step; split <;> linarith [hp i]
      have cnt : expertMistakes i (r :: rs) = expertMistakes i rs + 1 := by simp [expertMistakes,h]
      rw [cnt, pow_succ]; change w i ≤ _ * (run rs (step w r)).2 i; linarith

/-- **An interval mistake guarantee without restarting expert weights.**
For $n>0$ binary experts with unit initial weights, process any finite prefix and continue
on any subsequent finite block. Vote by total weight with ties going to true. After each
outcome halve precisely those wrong weights at or above $W/(4n)$ for the old total $W$.
If the learner makes $M$ mistakes on the block and any fixed expert makes $m$, then
$M\ln(8/7)\le \ln(8n)+m\ln 2$. Hence the same inequality applies to the least mistake
count among experts on that block; the prefix length is unrestricted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 18.4, p. 331, asks for an $O(m+\log n)$ bound on every contiguous
block in its thresholded binary prediction game, with $m$ the best expert's block error count.
The explicit constants, natural logarithms and per-expert finite inequality are proved here. -/
theorem interval_mistakes (past block : List (Round n)) (i : Fin n) :
    let w := (run past (fun _ => 1)).2
    ((run block w).1 : ℝ) * Real.log (8 / 7) ≤
      Real.log (8 * n) + expertMistakes i block * Real.log 2 := by
  let w := (run past (fun _ : Fin n => 1)).2
  have hn : 0 < n := i.pos
  have ini : FloorOK (fun _ : Fin n => 1) := by
    intro j; simp only [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hp,hfloor⟩ := invariant past (fun _ => 1) (fun _ => by norm_num) ini
  have up := upper hn block w hp
  have lo := lower block w hp i
  have pfin : ∀ j, 0 < (run block w).2 j := by
    exact (invariant block w hp hfloor).1
  have coordinate : (run block w).2 i ≤ total (run block w).2 :=
    single_le_sum (fun j _ => (pfin j).le) (mem_univ i)
  let F := total (run block w).2
  have Fp : 0 < F := (pfin i).trans_le coordinate
  have start := hfloor i
  have mul : (8/7 : ℝ) ^ (run block w).1 ≤ 8*(n : ℝ)* 2 ^ expertMistakes i block := by
    apply (mul_le_mul_iff_left₀ Fp).mp
    change (8 / 7 : ℝ) ^ _ * F ≤ _ * F
    calc _ ≤ total w := up
         _ ≤ 8*(n : ℝ)*w i := start
         _ ≤ 8*(n : ℝ)*((2:ℝ)^expertMistakes i block * (run block w).2 i) := by gcongr
         _ ≤ _ := by
           rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left coordinate (by positivity)
  have nz : 0 < (n : ℝ) := by exact_mod_cast hn
  have l := Real.log_le_log (by positivity) mul
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at l; exact l

end Cslib.MachineLearning.IntervalMajority
