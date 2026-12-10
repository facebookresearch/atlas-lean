/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalStopping.Secretary

/-!
# Finite-sample bounds for the secretary problem

We use Ferguson's threshold model (*Optimal Stopping and Applications*, Chapter 2, §2.1):
threshold `r` rejects the first `r - 1` candidates and then selects the first record.
For `n ≥ 1`, the rule rejecting the first `⌊n/e⌋` candidates has win probability at least
`1/e - 1/n`. The optimal threshold win probability is non-increasing in `n` and is bounded
below by its limit `1/e`. Every admissible threshold has win probability at most `1/e + 1/n`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1,
  <https://www.math.ucla.edu/~tom/Stopping/sr2.pdf>.
* T. Kesselheim, *Algorithms and Uncertainty*, Winter 2025/26, Lecture 10, Theorem 10.1 and
  the floor-cutoff calculation on page 1,
  <https://thomas-kesselheim.de/lecturenotes/aau/lecturenotes10.pdf>.
-/

public section

open Filter

namespace MathlibExt.Probability.Secretary

private theorem winProb_succ_eq_mul_harmonicTail {n t : ℕ} (ht : 0 < t) (htn : t < n) :
    winProb n (t + 1) = ((t : ℝ) / n) * harmonicTail n t := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold winProb
  rw [harmonicTail_eq_add htn]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

/-- **The finite `1/e` bound for the floor cutoff.** For `n ≥ 1`, rejecting the first
`⌊n/e⌋` candidates gives an admissible threshold `r = ⌊n/e⌋ + 1` whose win probability is at
least `1/e - 1/n` (Kesselheim, *Algorithms and Uncertainty*, Lecture 10, page 1). -/
theorem floor_div_exp_one_threshold_bound {n : ℕ} (hn : 1 ≤ n) :
    let t := ⌊(n : ℝ) / Real.exp 1⌋₊
    t + 1 ≤ n ∧ Real.exp (-1) - 1 / (n : ℝ) ≤ winProb n (t + 1) := by
  dsimp only
  set t := ⌊(n : ℝ) / Real.exp 1⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he := Real.exp_pos 1
  have htn : (t : ℝ) ≤ n / Real.exp 1 := Nat.floor_le (by positivity)
  have htlt : t < n := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hdiv : (n : ℝ) / Real.exp 1 < n := (div_lt_iff₀ he).mpr (by nlinarith)
    exact_mod_cast htn.trans_lt hdiv
  have hf : (n : ℝ) / Real.exp 1 - 1 ≤ t := by
    have h : (n : ℝ) / Real.exp 1 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  constructor
  · exact htlt
  · calc
      Real.exp (-1) - 1 / (n : ℝ) = ((n : ℝ) / Real.exp 1 - 1) / n := by
        rw [sub_div, Real.exp_neg]
        congr 1
        field_simp
      _ ≤ (t : ℝ) / n := div_le_div_of_nonneg_right hf hn'.le
      _ ≤ winProb n (t + 1) := by
        rcases Nat.eq_zero_or_pos t with ht | ht
        · simp [ht, winProb, hn'.le]
        · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
          have hlog : Real.log (Real.exp 1 * t) ≤ Real.log n :=
            (Real.log_le_log_iff (mul_pos he ht') hn').mpr (by
              rw [mul_comm]
              exact (le_div_iff₀ he).mp htn)
          rw [Real.log_mul he.ne' ht'.ne', Real.log_exp] at hlog
          have htail : 1 ≤ harmonicTail n t :=
            (show 1 ≤ Real.log n - Real.log t by linarith).trans
              (log_sub_log_le_harmonicTail ht htlt.le)
          rw [winProb_succ_eq_mul_harmonicTail ht htlt]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left htail
            (show 0 ≤ (t : ℝ) / n by positivity)

-- For a non-boundary cutoff, increasing the pool size by one gives a weighted average of the
-- two adjacent thresholds in the smaller pool.
private theorem winProb_succ_eq_weighted {n t : ℕ} (ht : 0 < t) (htn : t < n) :
    winProb (n + 1) (t + 1) =
      ((t : ℝ) / (n + 1)) * winProb n t + (1 - (t : ℝ) / (n + 1)) * winProb n (t + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast ht.trans htn
  have htail : harmonicTail (n + 1) t = harmonicTail n t + 1 / n := by
    unfold harmonicTail
    rw [Finset.sum_Ico_succ_top htn.le]
  calc
    winProb (n + 1) (t + 1) = winProb n (t + 1) -
        ((t : ℝ) / (n + 1)) * (winProb n (t + 1) - winProb n t) := by
      rw [winProb_succ_sub ht htn, winProb_succ_eq_mul_harmonicTail ht htn,
        winProb_succ_eq_mul_harmonicTail ht (htn.trans (Nat.lt_succ_self n)), htail]
      push_cast
      field_simp
      ring
    _ = _ := by ring

private theorem winProb_succ_le_winProb_optimalThreshold {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) (hrn : r ≤ n + 1) : winProb (n + 1) r ≤ winProb n (optimalThreshold n) := by
  have hfirst : 1 / ((n : ℝ) + 1) ≤ winProb n (optimalThreshold n) := by
    refine (one_div_le_one_div_of_le (show (0 : ℝ) < n by exact_mod_cast hn) (by linarith)).trans ?_
    simpa only [winProb, Nat.cast_one, sub_self, zero_mul, add_zero] using
      winProb_le_winProb_optimalThreshold hn le_rfl hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rcases eq_or_ne t 0 with rfl | ht
  · simpa [winProb] using hfirst
  rcases eq_or_ne t n with rfl | htn
  · simpa [winProb, harmonicTail] using hfirst
  have hlt : t < n := by omega
  have htpos : 0 < t := Nat.pos_of_ne_zero ht
  rw [winProb_succ_eq_weighted htpos hlt]
  set w : ℝ := (t : ℝ) / (n + 1)
  have hw0 : 0 ≤ w := by positivity
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr <| (div_le_one (by positivity)).mpr <| by
    exact_mod_cast (show t ≤ n + 1 by omega)
  calc
    w * winProb n t + (1 - w) * winProb n (t + 1) ≤
        w * winProb n (optimalThreshold n) + (1 - w) * winProb n (optimalThreshold n) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (winProb_le_winProb_optimalThreshold hn htpos hlt.le) hw0)
        (mul_le_mul_of_nonneg_left (winProb_le_winProb_optimalThreshold hn (by omega) hlt) hw1)
    _ = _ := by ring

/-- **Monotonicity of the optimal secretary win probability.** Increasing the positive number
of candidates cannot increase the win probability of the optimal threshold rule. -/
theorem winProb_optimalThreshold_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    winProb n (optimalThreshold n) ≤ winProb m (optimalThreshold m) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    exact (winProb_succ_le_winProb_optimalThreshold (hm.trans hmk) (one_le_optimalThreshold (k + 1))
      (optimalThreshold_le (Nat.succ_pos k))).trans ih

/-- **The optimal threshold wins with probability at least `1/e`.** For every positive number
of candidates, the optimal threshold win probability is at least its limit `1/e`. -/
theorem exp_neg_one_le_winProb_optimalThreshold {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-1) ≤ winProb n (optimalThreshold n) := by
  apply le_of_tendsto tendsto_winProb_optimalThreshold
  filter_upwards [eventually_ge_atTop n] with m hm
  exact winProb_optimalThreshold_le_of_le hn hm

/-- **Finite upper bound for secretary threshold rules.** For `1 ≤ r ≤ n`, threshold `r` has
win probability at most `1/e + 1/n`; in particular this holds for the optimal threshold. -/
theorem winProb_le_exp_neg_one_add_one_div {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    winProb n r ≤ Real.exp (-1) + 1 / (n : ℝ) := by
  by_cases hr1 : r = 1
  · subst r
    simp only [winProb, Nat.cast_one, sub_self, zero_mul, add_zero]
    linarith [Real.exp_pos (-1)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hr.trans hrn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  let t : ℝ := (r : ℝ) - 1
  have ht : 0 < t := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have he := Real.exp_pos 1
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn' (mul_pos he ht))
  rw [Real.log_div hn'.ne' (mul_pos he ht).ne', Real.log_mul he.ne' ht.ne', Real.log_exp] at hlog
  have htail : harmonicTail n r ≤ Real.log n - Real.log t := by
    refine (harmonicTail_le_log_sub_log (by omega) hrn).trans ?_
    exact sub_le_sub_right (Real.log_le_log (by linarith) (by linarith)) _
  have hmul := mul_le_mul_of_nonneg_left (htail.trans
    (show Real.log n - Real.log t ≤ (n : ℝ) / (Real.exp 1 * t) by linarith)) ht.le
  have hcancel : t * ((n : ℝ) / (Real.exp 1 * t)) = (n : ℝ) / Real.exp 1 := by
    field_simp
  rw [hcancel] at hmul
  calc
    winProb n r = (1 + t * harmonicTail n r) / n := rfl
    _ ≤ (1 + (n : ℝ) / Real.exp 1) / n :=
      div_le_div_of_nonneg_right (add_le_add_right hmul 1) hn'.le
    _ = _ := by
      rw [add_div, Real.exp_neg, add_comm]
      congr 1
      field_simp

end MathlibExt.Probability.Secretary
