/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Close

/-!
# Variance and rate bounds on good states

Draft. On a population whose `i`-th count is at least `N₀`, the carré du champ of `log (n i)`
is at most `4 inflow / n_i²`, the generator at most `2 inflow / n_i` in absolute value, and the
holding rate lies between `n_i b_i` and `1 + ∑_i inflow_i`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process

namespace ModelVar

variable {m : ℕ+} {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ}

/-- The carré du champ of `log (n i)`. -/
noncomputable def Gam (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m)
    (i : Fin (m : ℕ)) : ℝ :=
  ∑ e, eventRate K m b d p G e n * (Real.log (successor m e n i) - Real.log (n i)) ^ 2

theorem Gam_le (n : Population m) (i : Fin (m : ℕ)) (hn : 2 ≤ n i) :
    Gam K m b d p G n i ≤ (2 / n i) ^ 2 * LogCount.inflow K m b d p G n i := by
  refine LogCount.sum_rate_mul_le K b d p G n i _ (fun e he => ?_) fun e => ?_
  · rw [LogCount.successor_apply_of_ne e n (Ne.symm he), sub_self]; ring
  · have h := LogCount.abs_log_successor_sub_le e hn
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem abs_Lf_le (n : Population m) (i : Fin (m : ℕ)) (hn : 2 ≤ n i) :
    |LogCount.Lf K m b d p G n i| ≤ 2 / n i * LogCount.inflow K m b d p G n i := by
  rw [abs_le]
  constructor
  · have h := LogCount.sum_rate_mul_le K b d p G n i
      (fun e => -(Real.log (successor m e n i) - Real.log (n i))) (B := 2 / n i)
      (fun e he => by rw [LogCount.successor_apply_of_ne e n (Ne.symm he), sub_self, neg_zero])
      (fun e => (neg_le_abs _).trans (LogCount.abs_log_successor_sub_le e hn))
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    unfold LogCount.Lf
    linarith
  · exact LogCount.sum_rate_mul_le K b d p G n i _
      (fun e he => by rw [LogCount.successor_apply_of_ne e n (Ne.symm he), sub_self])
      (fun e => (le_abs_self _).trans (LogCount.abs_log_successor_sub_le e hn))

theorem holdRate_ge (hb : ∀ x, 0 ≤ b x) (n : Population m) (i : Fin (m : ℕ)) :
    (n i : ℝ) * b (trait m i) ≤ EventJumpHold.holdRate (eventRate K m b d p G) n := by
  have hr : eventRate K m b d p G (.inl i) n = n i * b (trait m i) :=
    max_eq_right (mul_nonneg (Nat.cast_nonneg _) (hb _))
  have htot : (n i : ℝ) * b (trait m i) ≤ EventJumpHold.totalRate (eventRate K m b d p G) n := by
    rw [← hr]
    exact Finset.single_le_sum (f := fun e => eventRate K m b d p G e n)
      (fun e _ => le_max_left _ _) (Finset.mem_univ _)
  unfold EventJumpHold.holdRate
  split_ifs with h
  · rw [h] at htot; linarith
  · exact htot

theorem totalRate_eq (n : Population m) :
    EventJumpHold.totalRate (eventRate K m b d p G) n =
      ∑ i, LogCount.inflow K m b d p G n i := by
  classical
  unfold EventJumpHold.totalRate
  have : ∀ i, LogCount.inflow K m b d p G n i =
      ∑ e, eventRate K m b d p G e n * (if LogCount.tgt e = i then 1 else 0) := fun i => by
    rw [LogCount.sum_rate_mul_eq K b d p G n i _ (fun e he => by simp [he])]
    simp [LogCount.tgt, LogCount.inflow]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]; simp

theorem holdRate_le (n : Population m) :
    EventJumpHold.holdRate (eventRate K m b d p G) n ≤
      1 + ∑ i, LogCount.inflow K m b d p G n i := by
  have h0 : 0 ≤ ∑ i, LogCount.inflow K m b d p G n i := by
    rw [← totalRate_eq]; exact Finset.sum_nonneg fun e _ => le_max_left _ _
  unfold EventJumpHold.holdRate
  split_ifs with h
  · linarith
  · rw [totalRate_eq]; linarith

end ModelVar

end WantedExt.Biology.HamiltonJacobiLimitWanted
