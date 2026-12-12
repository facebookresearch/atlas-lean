/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # A support bound from one-seat exchanges under harmonic satisfaction -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HarmonicSwapEntitlement
open Finset

/-- **Harmonic credit for an omitted candidate.** A voter with $t$ approved elected members
who approves the proposed newcomer gains $1/(t+1)$ when the newcomer is added. The approval
list $A$ consists only of the voter's existing representatives. A voter not approving the
newcomer gains nothing. The credit is the next increment of harmonic satisfaction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, discusses approval ballots.
The harmonic committee credit for a new representative is defined here. -/
def credit {W : Type*} (A : Finset W) (yes : Bool) : ℝ := if yes then 1 / (A.card + 1 : ℝ) else 0

/-- **Reciprocal representation bound at a swap-stable committee.** Let $k$ be the number
of seats. Fix an omitted candidate, and first add that candidate before removing one elected
member. Each supporting voter contributes $1/(t+1)$ to the addition gain, with $t$ its
current number of representatives. Removing an approved member after the addition costs
$1/(t+1)$ to a supporter and $1/t$ to a nonsupporter. An unapproved removal costs zero.
If none of the $k$ net swaps raises total satisfaction, the addition gain times $k+1$ is
at most the electorate size. Hence for any positive integer $l$ and a nonempty electorate,
a supporting bloc of at least $l/k$ of the electorate contains a voter already approving
at least $l$ elected members. The conclusion allows score ties and zero initial approvals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, pp. 223–224, describes approval voting.
The local harmonic swap certificate and bloc entitlement are proved here. -/
theorem bound {V W : Type*} [Fintype V] [Nonempty V] [Fintype W] [DecidableEq W]
    (A : V → Finset W) (yes : V → Bool) :
    let k : ℝ := Fintype.card W; let n : ℝ := Fintype.card V
    let G := ∑ i, credit (A i) (yes i)
    let cost := fun i w => if w ∈ A i then
      (if yes i then 1 / ((A i).card + 1 : ℝ) else 1 / ((A i).card : ℝ)) else 0
    (∀ w, G ≤ ∑ i, cost i w) → (k + 1) * G ≤ n ∧ ∀ (S : Finset V) (l : ℕ), 0 < l →
      (∀ i ∈ S, yes i=true) → l * n ≤ S.card * k → ∃ i ∈ S, l ≤ (A i).card := by
  classical
  intro k n G cost swaps
  have one i : (∑ w, cost i w) + credit (A i) (yes i) ≤ 1 := by
    dsimp [cost]; rw [sum_ite_mem]; cases yes i <;> simp [credit]
    · by_cases e : (A i).card=0 <;> simp [e]
    · have H : ((A i).card : ℝ) + 1 ≠ 0 := by positivity
      field_simp; linarith
  have total := sum_le_sum (s := (univ : Finset W)) (fun w _ => swaps w)
  simp only [sum_const, card_univ, nsmul_eq_mul] at total
  rw [sum_comm (f := fun w i => cost i w)] at total
  have h := sum_le_sum (s := (univ : Finset V)) (fun i _ => one i)
  rw [sum_add_distrib] at h; simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  change _ + G ≤ n at h; change k * G ≤ _ at total
  have nn i : 0 ≤ credit (A i) (yes i) := by dsimp [credit]; split_ifs <;> positivity
  have ng : 0 ≤ G := sum_nonneg (fun i _ => nn i)
  have kn : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨by linarith, ?_⟩; intro S l lp allY quota
  by_contra! weak
  have pos : 0 < (l : ℝ) := by exact_mod_cast lp
  have each i (hi : i ∈ S) : 1 ≤ l * credit (A i) (yes i) := by
    have z : ((A i).card : ℝ) + 1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt (weak i hi))
    simp only [credit, allY i hi, ite_true, one_div]; rw [← div_eq_mul_inv]
    exact (one_le_div (by positivity)).2 z
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => nn i)
  have small := sum_le_sum (s := S) (fun i hi => each i hi)
  rw [← mul_sum] at small; simp only [sum_const, nsmul_eq_mul, mul_one] at small
  have le : (S.card : ℝ) ≤ l * G := small.trans (mul_le_mul_of_nonneg_left sub pos.le)
  have nnv : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have gn : 0 < G := by by_contra! z; have := mul_nonpos_of_nonpos_of_nonneg (le.trans
      (mul_nonpos_of_nonneg_of_nonpos pos.le z)) kn; nlinarith [mul_pos pos nnv]
  have low := mul_le_mul_of_nonneg_right le kn
  have high := mul_pos pos (show 0 < n - k * G by linarith)
  linarith

end MathlibExt.GameTheory.HarmonicSwapEntitlement
