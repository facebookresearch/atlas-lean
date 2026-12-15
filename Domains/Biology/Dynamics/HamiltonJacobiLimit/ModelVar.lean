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

variable {a M L' : ℝ}

theorem le_exp_of_good (hK : 1 < K) {n : Population m} (hn : Good.GoodState K m a M L' n)
    (i j : Fin (m : ℕ)) :
    (n j : ℝ) ≤ n i * Real.exp (L' * Real.log K * dist (trait m j) (trait m i)) := by
  have hn0 : ∀ k, n k ≠ 0 := fun k => by have := hn.1 k; omega
  have hni : (0 : ℝ) < n i := by exact_mod_cast Nat.pos_of_ne_zero (hn0 i)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have h := hn.2.2.2 i (j - i)
  rw [add_sub_cancel] at h
  have hd : dist (trait m j) (trait m i) = |Grid.rep (trait m (j - i))| := by
    rw [Grid.dist_eq_abs_rep]
    congr 2
    rw [show j = i + (j - i) by abel, Grid.trait_add, add_sub_cancel_left, add_sub_cancel]
  rw [← div_le_iff₀' hni, LogCount.div_eq_exp_exponent hK (hn0 j) (hn0 i), hd]
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h hlogK.le])

theorem upper_of_good (hK : 1 < K) {n : Population m} (hn : Good.GoodState K m a M L' n)
    (i : Fin (m : ℕ)) : (n i : ℝ) ≤ (K : ℝ) ^ M := by
  have hn0 : n i ≠ 0 := by have := hn.1 i; omega
  have hni : (0 : ℝ) < n i := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have h := hn.2.2.1 i
  simp only [exponent, hn0, ↓reduceIte] at h
  rw [div_le_iff₀ hlogK] at h
  rw [← Real.exp_log hni, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < K))]
  exact Real.exp_le_exp.2 (by linarith [mul_comm (Real.log K) M])

theorem inflow_le_good (hK : 1 < K) (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) {bbar dbar pbar CRin : ℝ} (hbb : ∀ x, b x ≤ bbar)
    (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar)
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L' * |spacing m * Real.log K * ℓ|)) ≤ CRin)
    {n : Population m} (hn : Good.GoodState K m a M L' n) (i : Fin (m : ℕ)) :
    LogCount.inflow K m b d p G n i ≤ n i * (bbar + dbar + pbar * CRin) := by
  have h := LogCount.inflow_le K b d p hG0 (pbar := pbar) (L := L') (CR := CRin)
    (fun x => by rw [abs_of_nonneg (hp x)]; exact hpb x)
    (Real.log_nonneg (by exact_mod_cast hK.le)) hRin n i (le_exp_of_good hK hn i)
  rw [abs_of_nonneg (hb _), abs_of_nonneg (hd _)] at h
  have hb1 := hbb (trait m i)
  have hd1 := hdb (trait m i)
  have hni : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hb1 hni, mul_le_mul_of_nonneg_left hd1 hni]

/-- **Variance bound for the log-count test on good states.** -/
theorem test_var_le (hK : 1 < K) (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) {bbar dbar pbar CRin bmin : ℝ}
    (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar)
    (hbmin0 : 0 < bmin) (hbmin : ∀ x, bmin ≤ b x)
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L' * |spacing m * Real.log K * ℓ|)) ≤ CRin)
    (y : Population m) (hy : Good.GoodState K m a M L' y) (i : Fin (m : ℕ)) :
    EventJumpHold.holdRate (eventRate K m b d p G) y *
      ∫ e, (Compensated.test (jumpKernel K m b d p G) (fun n => Real.log (n i))
        (2 / (K : ℝ) ^ a) (Close.U K m a M L') y e) ^ 2 ∂JumpHold.stepMeasure
          (jumpKernel K m b d p G) ≤
      8 * (bbar + dbar + pbar * CRin) / (K : ℝ) ^ a +
        16 * (bbar + dbar + pbar * CRin) ^ 2 / (bmin * (K : ℝ) ^ a) := by
  set C := bbar + dbar + pbar * CRin
  have hN := Good.rpow_le_of_le_exponent hK (by have := hy.1 i; omega) (hy.2.1 i)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  have hni : (0 : ℝ) < y i := hN0.trans_le hN
  have hκ : (0 : ℝ) ≤ 2 / (K : ℝ) ^ a := by positivity
  have hjump : ∀ e, |Real.log (successor m e y i) - Real.log (y i)| ≤ 2 / (K : ℝ) ^ a :=
    fun e => (LogCount.abs_log_successor_sub_le e (hy.1 i)).trans
      (div_le_div_of_nonneg_left (by norm_num) hN0 hN)
  have h := Generator.holdRate_mul_integral_test_sq_le (eventRate K m b d p G) (successor m)
    (fun _ _ => le_max_left _ _) (fun n => Real.log (n i)) hκ (Close.U K m a M L') y hjump
  have hin := inflow_le_good hK hb hd hp hG0 hbb hdb hpb hRin hy i
  have hC : 0 ≤ C := by
    have := (le_max_left 0 _).trans (Finset.single_le_sum (f := fun e =>
      eventRate K m b d p G e y) (fun e _ => le_max_left _ _) (Finset.mem_univ (.inl i)))
    have h0 : 0 ≤ LogCount.inflow K m b d p G y i := by
      unfold LogCount.inflow
      exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    by_contra hneg; push Not at hneg
    nlinarith
  have hΓ : Gam K m b d p G y i ≤ 4 * C / (K : ℝ) ^ a := by
    refine (Gam_le y i (hy.1 i)).trans ?_
    calc (2 / (y i : ℝ)) ^ 2 * LogCount.inflow K m b d p G y i
        ≤ (2 / (y i : ℝ)) ^ 2 * (y i * C) := mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 4 * C / y i := by field_simp; ring
      _ ≤ 4 * C / (K : ℝ) ^ a := div_le_div_of_nonneg_left (by positivity) hN0 hN
  have hL : |LogCount.Lf K m b d p G y i| ≤ 2 * C := by
    refine (abs_Lf_le y i (hy.1 i)).trans ?_
    calc 2 / (y i : ℝ) * LogCount.inflow K m b d p G y i ≤ 2 / (y i : ℝ) * (y i * C) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 2 * C := by field_simp
  have hq : bmin * (K : ℝ) ^ a ≤ EventJumpHold.holdRate (eventRate K m b d p G) y := by
    refine le_trans ?_ (holdRate_ge hb y i)
    rw [mul_comm]
    exact mul_le_mul hN (hbmin _) hbmin0.le hni.le
  have hqpos : 0 < bmin * (K : ℝ) ^ a := by positivity
  have hL2 : (LogCount.Lf K m b d p G y i) ^ 2 ≤ 4 * C ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rw [sq_abs] at this; nlinarith
  have hfrac : 4 * (LogCount.Lf K m b d p G y i) ^ 2 /
      EventJumpHold.holdRate (eventRate K m b d p G) y ≤ 16 * C ^ 2 / (bmin * (K : ℝ) ^ a) := by
    calc 4 * (LogCount.Lf K m b d p G y i) ^ 2 / EventJumpHold.holdRate (eventRate K m b d p G) y
        ≤ 4 * (LogCount.Lf K m b d p G y i) ^ 2 / (bmin * (K : ℝ) ^ a) :=
          div_le_div_of_nonneg_left (by positivity) hqpos hq
      _ ≤ 16 * C ^ 2 / (bmin * (K : ℝ) ^ a) :=
          div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hgen : ∀ n : Population m, (∑ e, eventRate K m b d p G e n *
      (Real.log (successor m e n i) - Real.log (n i))) = LogCount.Lf K m b d p G n i :=
    fun n => rfl
  unfold jumpKernel
  refine h.trans ?_
  change 2 * Gam K m b d p G y i + 4 * (LogCount.Lf K m b d p G y i) ^ 2 /
    EventJumpHold.holdRate (eventRate K m b d p G) y ≤ _
  have : 2 * Gam K m b d p G y i ≤ 8 * C / (K : ℝ) ^ a := by
    have := mul_le_mul_of_nonneg_left hΓ (show (0 : ℝ) ≤ 2 by norm_num)
    calc 2 * Gam K m b d p G y i ≤ 2 * (4 * C / (K : ℝ) ^ a) := this
      _ = 8 * C / (K : ℝ) ^ a := by ring
  linarith

/-- **Rate bound on good states.** -/
theorem holdRate_le_good (hK : 1 < K) (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) {bbar dbar pbar CRin : ℝ}
    (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar)
    (hC : 0 ≤ bbar + dbar + pbar * CRin)
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L' * |spacing m * Real.log K * ℓ|)) ≤ CRin)
    (y : Population m) (hy : Good.GoodState K m a M L' y) :
    EventJumpHold.holdRate (eventRate K m b d p G) y ≤
      1 + (m : ℝ) * ((K : ℝ) ^ M * (bbar + dbar + pbar * CRin)) := by
  refine (holdRate_le y).trans ?_
  have : ∑ i, LogCount.inflow K m b d p G y i ≤ ∑ _i : Fin (m : ℕ),
      (K : ℝ) ^ M * (bbar + dbar + pbar * CRin) :=
    Finset.sum_le_sum fun i _ => (inflow_le_good hK hb hd hp hG0 hbb hdb hpb hRin hy i).trans
      (mul_le_mul_of_nonneg_right (upper_of_good hK hy i) hC)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

end ModelVar

end WantedExt.Biology.HamiltonJacobiLimitWanted
