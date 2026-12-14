/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Max

import all CSLibExt.Algorithms.Lean.Numerical.ShiftedSoftmax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order rounding error of shifted softmax

Proves Theorem 4.3, equation (4.11) of P. Blanchard, D. J. Higham and N. J. Higham,
*Accurately computing the log-sum-exp and softmax functions*, IMA Journal of Numerical Analysis
41(4) (2021), 2311–2330: for any nonempty input $x \in \mathbb{R}^{n+1}$ and any maximizing
index $k$, the two-pass shifted softmax evaluation satisfies
$$\|\operatorname{softmax}(x) - \operatorname{eval}(x, k, e)\|_\infty /
  \|\operatorname{softmax}(x)\|_\infty \le (n + 3 + 2\Delta) u + C u^2$$
uniformly over all $u \in (0, u_0]$, all maximizing indices $k$, and all $u$-bounded error
tuples $e$, where $\Delta = x_k - \min_i x_i$.
-/

namespace Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax

private lemma abs_exp_sub_one_sub_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1 - t| ≤ t ^ 2 := by
  have h := Real.exp_bound ht (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h
  have hsub : Real.exp t - (1 + t) = Real.exp t - 1 - t := by ring
  rw [hsub] at h
  nlinarith only [h, sq_nonneg t]

private lemma one_add_pow_le {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1) :
    (1 + u) ^ n ≤ 1 + (n : ℝ) * u + ((n : ℝ) * u) ^ 2 := by
  have h1 : (1 + u) ^ n ≤ Real.exp ((n : ℝ) * u) := by
    calc (1 + u) ^ n ≤ (Real.exp u) ^ n := by
          gcongr
          linarith only [Real.add_one_le_exp u]
      _ = Real.exp ((n : ℝ) * u) := by rw [← Real.exp_nat_mul]
  have h2 : |((n : ℝ) * u)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hu)]
    exact hnu
  have h3 := (abs_le.mp (abs_exp_sub_one_sub_le h2)).2
  linarith only [h1, h3]

private lemma roundedSum_foldl_bounds {m : ℕ} (k : Fin m) (w δ : Fin m → ℝ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, |δ i| ≤ u)
    (l : List (Fin m)) :
    (1 - u) ^ (l.countP (fun i => decide (i ≠ k))) *
        (l.map (fun i => if i = k then 0 else w i)).sum ≤
      l.foldl (fun s i => if i = k then s else (s + w i) * (1 + δ i)) 0 ∧
    l.foldl (fun s i => if i = k then s else (s + w i) * (1 + δ i)) 0 ≤
      (1 + u) ^ (l.countP (fun i => decide (i ≠ k))) *
        (l.map (fun i => if i = k then 0 else w i)).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.countP_append, List.countP_cons, List.countP_nil,
        List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero]
      set s := l.foldl (fun s i => if i = k then s else (s + w i) * (1 + δ i)) 0
      set S := (l.map (fun i => if i = k then 0 else w i)).sum
      set c := l.countP (fun i => decide (i ≠ k))
      by_cases hak : a = k
      · subst hak
        simpa [s, S, c] using ih
      · have hδa := abs_le.mp (hδ a)
        have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
        have h1pu : 1 ≤ 1 + u := by linarith only [hu0]
        have h1mu_le : 1 - u ≤ 1 := by linarith only [hu0]
        have hwa : 0 ≤ w a := hw a
        have hpow_le1 : (1 - u) ^ c ≤ 1 := pow_le_one₀ h1mu h1mu_le
        have hpow_ge1 : 1 ≤ (1 + u) ^ c := one_le_pow₀ h1pu
        have hS_nn : 0 ≤ S := List.sum_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          split_ifs
          · exact le_rfl
          · exact hw j
        simp only [hak, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, zero_add]
        constructor
        · calc (1 - u) ^ (c + 1) * (S + w a)
              = ((1 - u) ^ c * S + (1 - u) ^ c * w a) * (1 - u) := by rw [pow_succ]; ring
            _ ≤ (s + w a) * (1 - u) := by
                have hwa_le : (1 - u) ^ c * w a ≤ w a := by nlinarith only [hpow_le1, hwa]
                nlinarith only [ih.1, hwa_le, h1mu]
            _ ≤ (s + w a) * (1 + δ a) := by
                have hs_nn : 0 ≤ s := le_trans (mul_nonneg (pow_nonneg h1mu c) hS_nn) ih.1
                nlinarith only [hδa.1, hs_nn, hwa]
        · calc (s + w a) * (1 + δ a)
              ≤ (s + w a) * (1 + u) := by
                have hs_nn : 0 ≤ s := le_trans (mul_nonneg (pow_nonneg h1mu c) hS_nn) ih.1
                nlinarith only [hδa.2, hs_nn, hwa]
            _ ≤ ((1 + u) ^ c * S + (1 + u) ^ c * w a) * (1 + u) := by
                have hwa_le : w a ≤ (1 + u) ^ c * w a := by nlinarith only [hpow_ge1, hwa]
                nlinarith only [ih.2, hwa_le, h1pu]
            _ = (1 + u) ^ (c + 1) * (S + w a) := by rw [pow_succ]; ring

private lemma countP_ne_finRange {n : ℕ} (k : Fin (n + 1)) :
    (List.finRange (n + 1)).countP (fun i => decide (i ≠ k)) = n := by
  have h1 : (List.finRange (n + 1)).countP (fun i => decide (i ≠ k)) =
      (Finset.univ.erase k).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange (n + 1)).filter _)]
    congr 1
    ext i
    simp [Finset.mem_erase]
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

private lemma sum_map_finRange_ite {n : ℕ} (k : Fin (n + 1)) (w : Fin (n + 1) → ℝ) :
    ((List.finRange (n + 1)).map (fun i => if i = k then 0 else w i)).sum =
      ∑ j ∈ Finset.univ.erase k, w j := by
  have hfin : (Finset.univ : Finset (Fin (n + 1))) = (List.finRange (n + 1)).toFinset := by
    ext i; simp
  have hnd : (List.finRange (n + 1)).Nodup := List.nodup_finRange (n + 1)
  have hsum : ((List.finRange (n + 1)).map (fun i => if i = k then 0 else w i)).sum =
      ∑ j : Fin (n + 1), if j = k then 0 else w j := by
    rw [hfin, List.sum_toFinset _ hnd]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [(Finset.mem_erase.mp hj).1]

private lemma softmax_eq_shifted {n : ℕ} (x : Fin (n + 1) → ℝ) (k i : Fin (n + 1)) :
    Cslib.MachineLearning.softmax x i =
      Real.exp (x i - x k) / (1 + ∑ j ∈ Finset.univ.erase k, Real.exp (x j - x k)) := by
  unfold Cslib.MachineLearning.softmax Real.softmax
  have hpos : Real.exp (x k) ≠ 0 := (Real.exp_pos _).ne'
  have hnum : Real.exp (x i) = Real.exp (x k) * Real.exp (x i - x k) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : ∑ j : Fin (n + 1), Real.exp (x j) =
      Real.exp (x k) * (1 + ∑ j ∈ Finset.univ.erase k, Real.exp (x j - x k)) := by
    rw [mul_add, mul_one, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hnum, hden, mul_div_mul_left _ _ hpos]

private lemma norm_softmax_eq {n : ℕ} (x : Fin (n + 1) → ℝ) {k : Fin (n + 1)}
    (hk : ∀ i, x i ≤ x k) :
    ‖Cslib.MachineLearning.softmax x‖ =
      1 / (1 + ∑ j ∈ Finset.univ.erase k, Real.exp (x j - x k)) := by
  set D := 1 + ∑ j ∈ Finset.univ.erase k, Real.exp (x j - x k)
  have hD : 0 < D := by
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, Real.exp (x j - x k) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith only [hnn]
  have hle : ‖Cslib.MachineLearning.softmax x‖ ≤ 1 / D := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (Cslib.MachineLearning.softmax_nonneg x i),
      softmax_eq_shifted x k i]
    have hexp : Real.exp (x i - x k) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith only [hk i]
    exact div_le_div_of_nonneg_right hexp hD.le
  have hge : 1 / D ≤ ‖Cslib.MachineLearning.softmax x‖ := by
    have hk_le := norm_le_pi_norm (Cslib.MachineLearning.softmax x) k
    rw [Real.norm_eq_abs, abs_of_nonneg (Cslib.MachineLearning.softmax_nonneg x k),
      softmax_eq_shifted x k k, sub_self, Real.exp_zero] at hk_le
    exact hk_le
  exact le_antisymm hle hge

private lemma coord_error_bound {n : ℕ} {Δ u u₀ S s δS ρsum ai wi εi ri dvi aoi : ℝ}
    {K2 K3 K4 K5 K6 C : ℝ} {sumε sumr : ℝ}
    (hΔ : 0 ≤ Δ) (hu0 : 0 < u) (hu : u ≤ u₀)
    (hS_nn : 0 ≤ S)
    (hai_pos : 0 < ai) (hai_le1 : ai ≤ 1)
    (h1s_pos : (1 / 2) * (1 + S) ≤ 1 + s)
    (hwi : wi = ai * (1 + εi + ri))
    (hδS_eq : δS = sumε + sumr + ρsum) (hs_eq : s = S + δS)
    (hεi : |εi| ≤ (Δ + 1) * u) (hri : |ri| ≤ K3 * u ^ 2)
    (hsumr : |sumr| ≤ K3 * S * u ^ 2)
    (hδS_bound : |δS| ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * S * u)
    (hdvi : |dvi| ≤ u) (haoi : |aoi| ≤ u) (hao_ge : 1 / 2 ≤ 1 + aoi)
    (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) (hK4 : 0 ≤ K4) (hK5 : 0 ≤ K5) (hK6 : 0 ≤ K6)
    (hK4_def : K4 = 2 * K3 + (Δ + 1 + K3 * u₀) + ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀))
    (hK5_def : K5 = ((n : ℝ) + 3 + 2 * Δ) + (K2 + K4) * u₀)
    (hK6_def : K6 = 4 * (((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) + 1 +
      ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u₀))
    (hC_def : C = K2 + K4 + K5 * K6)
    (hL_core : |ai * ((1 + S) * εi - sumε + (1 + S) * (dvi - aoi) - ρsum)| ≤
      ((n : ℝ) + 3 + 2 * Δ) * (1 + S) * u + K2 * (1 + S) * u ^ 2) :
    |wi / ((1 + s) * (1 + aoi)) * (1 + dvi) - ai / (1 + S)| ≤
      (((n : ℝ) + 3 + 2 * Δ) * u + C * u ^ 2) * (1 / (1 + S)) := by
  have h1S_pos : 0 < 1 + S := by linarith only [hS_nn]
  have hu₀_nn : 0 ≤ u₀ := le_trans hu0.le hu
  have hD_ge : (1 / 4) * (1 + S) ^ 2 ≤ (1 + S) * ((1 + s) * (1 + aoi)) := by
    have hprod : (1 / 4) * (1 + S) ≤ (1 + s) * (1 + aoi) := by
      nlinarith only [h1s_pos, hao_ge, h1S_pos]
    nlinarith only [hprod, h1S_pos]
  have hD_pos : 0 < (1 + S) * ((1 + s) * (1 + aoi)) := by
    nlinarith only [hD_ge, sq_pos_of_pos h1S_pos]
  let N : ℝ := (1 + S) * wi * (1 + dvi) - ai * ((1 + s) * (1 + aoi))
  have hdiff_eq : wi / ((1 + s) * (1 + aoi)) * (1 + dvi) - ai / (1 + S) =
      N / ((1 + S) * ((1 + s) * (1 + aoi))) := by
    have h1 : (1 + s) * (1 + aoi) ≠ 0 := by nlinarith only [h1s_pos, hao_ge, h1S_pos]
    have h2 : (1 + S) ≠ 0 := h1S_pos.ne'
    have h3 : 1 + s ≠ 0 := by nlinarith only [h1s_pos, h1S_pos]
    dsimp only [N]
    field_simp [h1, h2, h3]
  let L : ℝ := ai * ((1 + S) * εi - sumε + (1 + S) * (dvi - aoi) - ρsum)
  let Q : ℝ := ai * ((1 + S) * (ri + (εi + ri) * dvi) - sumr - δS * aoi)
  have hN_eq : N = L + Q := by
    dsimp only [N, L, Q]
    have h1 : (1 + s) * (1 + aoi) =
        (1 + S) + (1 + S) * aoi + (sumε + sumr + ρsum) + δS * aoi := by
      rw [hs_eq, ← hδS_eq]; ring
    rw [hwi, h1]
    ring
  have hQ_bound : |Q| ≤ K4 * (1 + S) * u ^ 2 := by
    dsimp only [Q]
    rw [abs_mul, abs_of_pos hai_pos]
    have h1 : |(1 + S) * (ri + (εi + ri) * dvi)| ≤
        (1 + S) * (K3 + (Δ + 1 + K3 * u₀)) * u ^ 2 := by
      rw [abs_mul, abs_of_pos h1S_pos]
      have hεr : |εi + ri| ≤ (Δ + 1 + K3 * u₀) * u := by
        have hru : K3 * u ^ 2 ≤ K3 * u₀ * u := by
          have h1 : u ^ 2 ≤ u₀ * u := by nlinarith only [hu, hu0]
          nlinarith only [h1, hK3]
        calc |εi + ri| ≤ |εi| + |ri| := abs_add_le _ _
          _ ≤ (Δ + 1) * u + K3 * u ^ 2 := add_le_add hεi hri
          _ ≤ (Δ + 1 + K3 * u₀) * u := by linarith only [hru]
      have hprod : |(εi + ri) * dvi| ≤ (Δ + 1 + K3 * u₀) * u ^ 2 := by
        rw [abs_mul]
        have h4 := mul_le_mul hεr hdvi (abs_nonneg _) (by positivity)
        linarith only [h4]
      have hsum : |ri + (εi + ri) * dvi| ≤ (K3 + (Δ + 1 + K3 * u₀)) * u ^ 2 := by
        calc |ri + (εi + ri) * dvi| ≤ |ri| + |(εi + ri) * dvi| := abs_add_le _ _
          _ ≤ K3 * u ^ 2 + (Δ + 1 + K3 * u₀) * u ^ 2 := add_le_add hri hprod
          _ = (K3 + (Δ + 1 + K3 * u₀)) * u ^ 2 := by ring
      nlinarith only [hsum, h1S_pos]
    have h2 : |δS * aoi| ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * S * u ^ 2 := by
      rw [abs_mul]
      have h4 := mul_le_mul hδS_bound haoi (abs_nonneg _) (by positivity)
      linarith only [h4]
    have htri : |(1 + S) * (ri + (εi + ri) * dvi) - sumr - δS * aoi| ≤
        |(1 + S) * (ri + (εi + ri) * dvi)| + |sumr| + |δS * aoi| :=
      le_trans (abs_sub _ _) (add_le_add (abs_sub _ _) le_rfl)
    have h3 : |(1 + S) * (ri + (εi + ri) * dvi) - sumr - δS * aoi| ≤ K4 * (1 + S) * u ^ 2 := by
      rw [hK4_def]
      have hS1 : S ≤ 1 + S := by linarith only []
      have hnn1 : 0 ≤ K3 * u ^ 2 := by positivity
      have hnn2 : 0 ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u ^ 2 := by positivity
      nlinarith only [htri, h1, hsumr, h2, hS1, hnn1, hnn2]
    have h4 : ai * (K4 * (1 + S) * u ^ 2) ≤ K4 * (1 + S) * u ^ 2 := by
      have hnn : 0 ≤ K4 * (1 + S) * u ^ 2 := by positivity
      nlinarith only [hnn, hai_le1]
    exact le_trans (mul_le_mul_of_nonneg_left h3 hai_pos.le) h4
  have hN_bound : |N| ≤ ((n : ℝ) + 3 + 2 * Δ) * (1 + S) * u + (K2 + K4) * (1 + S) * u ^ 2 := by
    rw [hN_eq]
    have htri := abs_add_le L Q
    linarith only [htri, hL_core, hQ_bound]
  have hN_lin : |N| ≤ K5 * (1 + S) * u := by
    have h1 : (K2 + K4) * (1 + S) * u ^ 2 ≤ (K2 + K4) * u₀ * (1 + S) * u := by
      have h1a : u ^ 2 ≤ u₀ * u := by nlinarith only [hu, hu0]
      have hnn : 0 ≤ (K2 + K4) * (1 + S) := by positivity
      nlinarith only [h1a, hnn]
    rw [hK5_def]
    linarith only [hN_bound, h1]
  have hden_diff : |(1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1| ≤ K6 * u := by
    have hne : (1 + S) * ((1 + s) * (1 + aoi)) ≠ 0 := hD_pos.ne'
    have heq : (1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1 =
        -((1 + S) * (δS + (1 + S) * aoi + δS * aoi)) /
          ((1 + S) * ((1 + s) * (1 + aoi))) := by
      have h1s_ne : 1 + (S + δS) ≠ 0 := by nlinarith only [h1s_pos, h1S_pos, hs_eq]
      have hne' : (1 + S) * ((1 + (S + δS)) * (1 + aoi)) ≠ 0 := by rwa [← hs_eq]
      rw [hs_eq]
      field_simp [hne', h1s_ne]
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos hD_pos, abs_mul, abs_of_pos h1S_pos]
    have hnum_le : |δS + (1 + S) * aoi + δS * aoi| ≤
        (((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) + 1 +
          ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u₀) * (1 + S) * u := by
      have h1 : |δS| ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * (1 + S) * u := by
        have hnn : 0 ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u := by positivity
        nlinarith only [hδS_bound, hnn]
      have h2 : |(1 + S) * aoi| ≤ (1 + S) * u := by
        rw [abs_mul, abs_of_pos h1S_pos]
        exact mul_le_mul_of_nonneg_left haoi h1S_pos.le
      have h3 : |δS * aoi| ≤
          ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u₀ * (1 + S) * u := by
        rw [abs_mul]
        have h3a := mul_le_mul h1 haoi (abs_nonneg _) (by positivity)
        have h3b : u * u ≤ u₀ * u := by nlinarith only [hu, hu0]
        have hnn : 0 ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * (1 + S) := by positivity
        nlinarith only [h3a, h3b, hnn]
      have htri : |δS + (1 + S) * aoi + δS * aoi| ≤
          |δS| + |(1 + S) * aoi| + |δS * aoi| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, h1, h2, h3]
    rw [div_le_iff₀ hD_pos]
    have h4 : (1 + S) * |δS + (1 + S) * aoi + δS * aoi| ≤ (K6 / 4) * (1 + S) ^ 2 * u := by
      rw [hK6_def]
      nlinarith only [hnum_le, h1S_pos]
    have hK6u : 0 ≤ K6 * u := by positivity
    nlinarith only [h4, hD_ge, hK6u]
  rw [hdiff_eq]
  have hsplit_fin : N / ((1 + S) * ((1 + s) * (1 + aoi))) =
      N / (1 + S) ^ 2 +
        (N / (1 + S) ^ 2) * ((1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1) := by
    have hne1 : (1 + S) ^ 2 ≠ 0 := (sq_pos_of_pos h1S_pos).ne'
    have hne2 : (1 + S) * ((1 + s) * (1 + aoi)) ≠ 0 := hD_pos.ne'
    field_simp [hne1, hne2]
    ring
  rw [hsplit_fin]
  have hpart1 : |N / (1 + S) ^ 2| ≤
      (((n : ℝ) + 3 + 2 * Δ) * u + (K2 + K4) * u ^ 2) * (1 / (1 + S)) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos h1S_pos), div_le_iff₀ (sq_pos_of_pos h1S_pos)]
    have hsimp : (((n : ℝ) + 3 + 2 * Δ) * u + (K2 + K4) * u ^ 2) * (1 / (1 + S)) * (1 + S) ^ 2 =
        ((n : ℝ) + 3 + 2 * Δ) * (1 + S) * u + (K2 + K4) * (1 + S) * u ^ 2 := by
      have hne : 1 + S ≠ 0 := h1S_pos.ne'
      field_simp [hne]
    rw [hsimp]
    exact hN_bound
  have hpart2 : |(N / (1 + S) ^ 2) *
      ((1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1)| ≤
      (K5 * K6 * u ^ 2) * (1 / (1 + S)) := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos h1S_pos)]
    have hNdiv : |N| / (1 + S) ^ 2 ≤ K5 * u * (1 / (1 + S)) := by
      rw [div_le_iff₀ (sq_pos_of_pos h1S_pos)]
      have hsimp : K5 * u * (1 / (1 + S)) * (1 + S) ^ 2 = K5 * (1 + S) * u := by
        have hne : 1 + S ≠ 0 := h1S_pos.ne'
        field_simp [hne]
      rw [hsimp]
      exact hN_lin
    have hmul := mul_le_mul hNdiv hden_diff (abs_nonneg _) (by positivity)
    linarith only [hmul]
  calc |N / (1 + S) ^ 2 + (N / (1 + S) ^ 2) *
        ((1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1)|
      ≤ |N / (1 + S) ^ 2| +
        |(N / (1 + S) ^ 2) *
          ((1 + S) ^ 2 / ((1 + S) * ((1 + s) * (1 + aoi))) - 1)| := abs_add_le _ _
    _ ≤ (((n : ℝ) + 3 + 2 * Δ) * u + (K2 + K4) * u ^ 2) * (1 / (1 + S)) +
        (K5 * K6 * u ^ 2) * (1 / (1 + S)) := add_le_add hpart1 hpart2
    _ = (((n : ℝ) + 3 + 2 * Δ) * u + C * u ^ 2) * (1 / (1 + S)) := by
        rw [hC_def]; ring

private lemma linear_core_bound {n : ℕ} {k i : Fin (n + 1)} {a ε : Fin (n + 1) → ℝ}
    {S Δ u ρsum K2 dvi aoi : ℝ}
    (hΔ : 0 ≤ Δ) (hu0 : 0 < u) (hS_nn : 0 ≤ S) (hS_le : S ≤ (n : ℝ)) (hK2 : 0 ≤ K2)
    (ha_pos : ∀ j, 0 < a j) (ha_le1 : ∀ j, a j ≤ 1) (hak : a k = 1)
    (hS_def : S = ∑ j ∈ Finset.univ.erase k, a j)
    (hε_bound : ∀ j, |ε j| ≤ (Δ + 1) * u) (hεk_bound : |ε k| ≤ u)
    (hsum_ε : |∑ j ∈ Finset.univ.erase k, a j * ε j| ≤ (Δ + 1) * S * u)
    (hρsum : |ρsum| ≤ (n : ℝ) * S * u + K2 * S * u ^ 2)
    (hdvi : |dvi| ≤ u) (haoi : |aoi| ≤ u) :
    |a i * ((1 + S) * ε i - (∑ j ∈ Finset.univ.erase k, a j * ε j) +
      (1 + S) * (dvi - aoi) - ρsum)| ≤
      ((n : ℝ) + 3 + 2 * Δ) * (1 + S) * u + K2 * (1 + S) * u ^ 2 := by
  have h1S_pos : 0 < 1 + S := by linarith only [hS_nn]
  have hdiv_add : |(1 + S) * (dvi - aoi)| ≤ 2 * (1 + S) * u := by
    rw [abs_mul, abs_of_pos h1S_pos]
    have h1 : |dvi - aoi| ≤ 2 * u := by
      calc |dvi - aoi| ≤ |dvi| + |aoi| := abs_sub _ _
        _ ≤ u + u := add_le_add hdvi haoi
        _ = 2 * u := by ring
    nlinarith only [h1, h1S_pos]
  by_cases hik : i = k
  · subst hik
    rw [hak, one_mul]
    have hε_part : |(1 + S) * ε i - ∑ j ∈ Finset.univ.erase i, a j * ε j| ≤
        ((1 + S) + (Δ + 1) * S) * u := by
      calc |(1 + S) * ε i - ∑ j ∈ Finset.univ.erase i, a j * ε j|
          ≤ |(1 + S) * ε i| + |∑ j ∈ Finset.univ.erase i, a j * ε j| := abs_sub _ _
        _ ≤ (1 + S) * u + (Δ + 1) * S * u := by
            rw [abs_mul, abs_of_pos h1S_pos]
            exact add_le_add (mul_le_mul_of_nonneg_left hεk_bound h1S_pos.le) hsum_ε
        _ = ((1 + S) + (Δ + 1) * S) * u := by ring
    have htri : |(1 + S) * ε i - (∑ j ∈ Finset.univ.erase i, a j * ε j) +
        (1 + S) * (dvi - aoi) - ρsum| ≤
        |(1 + S) * ε i - ∑ j ∈ Finset.univ.erase i, a j * ε j| +
        |(1 + S) * (dvi - aoi)| + |ρsum| :=
      le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hcoef : (1 + S) + (Δ + 1) * S + 2 * (1 + S) + (n : ℝ) * S ≤
        ((n : ℝ) + 3 + 2 * Δ) * (1 + S) := by nlinarith only [hS_le, hS_nn, hΔ]
    have hK2S : K2 * S * u ^ 2 ≤ K2 * (1 + S) * u ^ 2 := by
      have hnn : 0 ≤ K2 * u ^ 2 := by positivity
      nlinarith only [hnn]
    nlinarith only [htri, hε_part, hdiv_add, hρsum, hcoef, hK2S, hu0]
  · have himem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have hsplit : (1 + S) * ε i - ∑ j ∈ Finset.univ.erase k, a j * ε j =
        (1 + S - a i) * ε i - ∑ j ∈ (Finset.univ.erase k).erase i, a j * ε j := by
      rw [← Finset.add_sum_erase _ _ himem]; ring
    have hSa : ∑ j ∈ (Finset.univ.erase k).erase i, a j = S - a i := by
      have h1 := Finset.add_sum_erase (Finset.univ.erase k) a himem
      linarith only [h1, hS_def]
    have hSa_nn : 0 ≤ S - a i := by
      rw [← hSa]; exact Finset.sum_nonneg fun j _ => (ha_pos j).le
    have h1Sa_nn : 0 ≤ 1 + S - a i := by linarith only [hSa_nn]
    have hε_part : |(1 + S) * ε i - ∑ j ∈ Finset.univ.erase k, a j * ε j| ≤
        (2 * S + 1 - 2 * a i) * (Δ + 1) * u := by
      rw [hsplit]
      have h2 : |∑ j ∈ (Finset.univ.erase k).erase i, a j * ε j| ≤
          (S - a i) * ((Δ + 1) * u) := by
        calc |∑ j ∈ (Finset.univ.erase k).erase i, a j * ε j|
            ≤ ∑ j ∈ (Finset.univ.erase k).erase i, |a j * ε j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ (Finset.univ.erase k).erase i, a j * ((Δ + 1) * u) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_of_pos (ha_pos j)]
              exact mul_le_mul_of_nonneg_left (hε_bound j) (ha_pos j).le
          _ = (S - a i) * ((Δ + 1) * u) := by rw [← Finset.sum_mul, hSa]
      calc |(1 + S - a i) * ε i - ∑ j ∈ (Finset.univ.erase k).erase i, a j * ε j|
          ≤ |(1 + S - a i) * ε i| + |∑ j ∈ (Finset.univ.erase k).erase i, a j * ε j| :=
            abs_sub _ _
        _ ≤ (1 + S - a i) * ((Δ + 1) * u) + (S - a i) * ((Δ + 1) * u) := by
            rw [abs_mul, abs_of_nonneg h1Sa_nn]
            exact add_le_add (mul_le_mul_of_nonneg_left (hε_bound i) h1Sa_nn) h2
        _ = (2 * S + 1 - 2 * a i) * (Δ + 1) * u := by ring
    have hL1 : |a i * ((1 + S) * ε i - (∑ j ∈ Finset.univ.erase k, a j * ε j) +
        (1 + S) * (dvi - aoi) - ρsum)| ≤
        a i * ((2 * S + 1 - 2 * a i) * (Δ + 1) * u + 2 * (1 + S) * u +
          ((n : ℝ) * S * u + K2 * S * u ^ 2)) := by
      rw [abs_mul, abs_of_pos (ha_pos i)]
      refine mul_le_mul_of_nonneg_left ?_ (ha_pos i).le
      have htri : |(1 + S) * ε i - (∑ j ∈ Finset.univ.erase k, a j * ε j) +
          (1 + S) * (dvi - aoi) - ρsum| ≤
          |(1 + S) * ε i - ∑ j ∈ Finset.univ.erase k, a j * ε j| +
          |(1 + S) * (dvi - aoi)| + |ρsum| :=
        le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [htri, hε_part, hdiv_add, hρsum]
    have hΔ_coef : a i * (2 * S + 1 - 2 * a i) * Δ ≤ 2 * Δ * (1 + S) := by
      have h1 : 2 * S + 1 - 2 * a i ≤ 2 * (1 + S) := by linarith only [ha_pos i]
      have h2 : a i * (2 * S + 1 - 2 * a i) ≤ 2 * (1 + S) := by
        nlinarith only [h1, ha_le1 i, ha_pos i, hS_nn]
      nlinarith only [h2, hΔ]
    have hconst_coef : a i * ((2 * S + 1 - 2 * a i) + 2 * (1 + S) + (n : ℝ) * S) ≤
        ((n : ℝ) + 3) * (1 + S) := by
      have hid : ((n : ℝ) + 3) * (1 + S) -
          a i * ((2 * S + 1 - 2 * a i) + 2 * (1 + S) + (n : ℝ) * S) =
          (1 - a i) * (((n : ℝ) + 3) * S + ((n : ℝ) + 3)) + a i * ((n : ℝ) - S) +
            2 * (a i) ^ 2 := by ring
      have hnn : 0 ≤ (1 - a i) * (((n : ℝ) + 3) * S + ((n : ℝ) + 3)) +
          a i * ((n : ℝ) - S) + 2 * (a i) ^ 2 := by
        have h1 : 0 ≤ 1 - a i := by linarith only [ha_le1 i]
        have h2 : 0 ≤ ((n : ℝ) + 3) * S + ((n : ℝ) + 3) := by positivity
        have h3 : 0 ≤ (n : ℝ) - S := by linarith only [hS_le]
        nlinarith only [h1, h2, h3, sq_nonneg (a i), ha_pos i]
      linarith only [hid, hnn]
    have hK2S : a i * (K2 * S * u ^ 2) ≤ K2 * (1 + S) * u ^ 2 := by
      have hnn : 0 ≤ K2 * u ^ 2 := by positivity
      have h1 : a i * S ≤ 1 + S := by nlinarith only [ha_le1 i, hS_nn]
      calc a i * (K2 * S * u ^ 2) = (a i * S) * (K2 * u ^ 2) := by ring
        _ ≤ (1 + S) * (K2 * u ^ 2) := mul_le_mul_of_nonneg_right h1 hnn
        _ = K2 * (1 + S) * u ^ 2 := by ring
    nlinarith only [hL1, hΔ_coef, hconst_coef, hK2S, hu0]

/-- **First-order relative error of the shifted softmax.** On a nonempty input, the error
coefficient is the dimension plus two plus twice the input spread. The quadratic remainder
is uniform over every choice of maximizing index and over all allowed operation errors.

This is Blanchard, Higham and Higham, *Accurately computing the log-sum-exp and softmax
functions*, IMA Journal of Numerical Analysis 41(4) (2021), 2311–2330, Theorem 4.3,
equation (4.11) for Algorithm 4.1. The sup norm is the standard norm on finite real tuples. -/
public theorem exists_relative_error_le {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ k : Fin (n + 1), (∀ i, x i ≤ x k) →
        ∀ e : Errors (n + 1), e.Bounded u →
          ‖Cslib.MachineLearning.softmax x - eval x k e‖ / ‖Cslib.MachineLearning.softmax x‖ ≤
            ((n + 1 : ℕ) + 2 + 2 * (x k - Finset.univ.inf' Finset.univ_nonempty x)) * u +
              C * u ^ 2 := by
  let xmax := Finset.univ.sup' Finset.univ_nonempty x
  let xmin := Finset.univ.inf' Finset.univ_nonempty x
  let Δ := xmax - xmin
  have hΔ : 0 ≤ Δ := by
    have hle : xmin ≤ xmax :=
      le_trans (Finset.inf'_le x (Finset.mem_univ (0 : Fin (n + 1))))
        (Finset.le_sup' x (Finset.mem_univ (0 : Fin (n + 1))))
    linarith only [hle]
  let M : ℝ := (n : ℝ) + 2 + Δ
  have hM : 2 ≤ M := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [M]; linarith only [hn, hΔ]
  let u₀ : ℝ := 1 / (8 * M)
  have hu₀ : 0 < u₀ := by positivity
  let K1 : ℝ := 2 * Δ + 2
  let K2 : ℝ := (n : ℝ) ^ 2 + (n : ℝ) * K1 + (n : ℝ) ^ 2 * K1 * u₀
  let K3 : ℝ := Δ ^ 2 + 2 * Δ
  let K4 : ℝ := 2 * K3 + (Δ + 1 + K3 * u₀) + ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀)
  let K5 : ℝ := ((n : ℝ) + 3 + 2 * Δ) + (K2 + K4) * u₀
  let K6 : ℝ := 4 * (((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) + 1 +
      ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u₀)
  let C : ℝ := K2 + K4 + K5 * K6
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  have hK4 : 0 ≤ K4 := by positivity
  have hK5 : 0 ≤ K5 := by positivity
  have hK6 : 0 ≤ K6 := by positivity
  have hC : 0 ≤ C := by positivity
  refine ⟨C, u₀, hC, hu₀, fun u hu0 hu k hk e he => ?_⟩
  unfold Errors.Bounded at he
  obtain ⟨he_sub, he_exp, he_addW, he_addOne, he_div⟩ := he
  have hxk : x k = xmax := by
    refine le_antisymm (Finset.le_sup' x (Finset.mem_univ k)) ?_
    exact Finset.sup'_le _ _ fun i _ => hk i
  have hΔk : x k - xmin = Δ := by simp only [Δ, hxk]
  rw [hΔk]
  have hMu0 : M * u₀ = 1 / 8 := by
    have hMne : M ≠ 0 := by linarith only [hM]
    dsimp only [u₀]; field_simp
  have huM : u * M ≤ 1 / 8 := by nlinarith only [hu, hM, hMu0]
  have hu_le1 : u ≤ 1 / 16 := by nlinarith only [huM, hM, hu0]
  have hΔu : Δ * u ≤ 1 / 8 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle : Δ ≤ M := by dsimp only [M]; linarith only [hn]
    nlinarith only [huM, hle, hu0]
  have hnu : (n : ℝ) * u ≤ 1 / 8 := by
    have hle : (n : ℝ) ≤ M := by dsimp only [M]; linarith only [hΔ]
    nlinarith only [huM, hle, hu0]
  have hK3u : K3 * u ≤ Δ + 1 := by
    dsimp only [K3]
    nlinarith only [hΔu, hΔ, hu_le1, hu0]
  let a : Fin (n + 1) → ℝ := fun j => Real.exp (x j - x k)
  let S : ℝ := ∑ j ∈ Finset.univ.erase k, a j
  have ha_pos : ∀ j, 0 < a j := fun j => Real.exp_pos _
  have ha_le1 : ∀ j, a j ≤ 1 := fun j => by
    dsimp only [a]; rw [Real.exp_le_one_iff]; linarith only [hk j]
  have hak : a k = 1 := by simp [a]
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => (ha_pos j).le
  have hS_le : S ≤ (n : ℝ) := by
    calc S ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) := Finset.sum_le_sum fun j _ => ha_le1 j
      _ = (n : ℝ) := by simp
  have h1S_pos : 0 < 1 + S := by linarith only [hS_nn]
  have hu₀_nn : 0 ≤ u₀ := le_trans hu0.le hu
  let w := roundedWeight x k e
  let ε : Fin (n + 1) → ℝ := fun j => (x j - x k) * e.subtract j + e.exp j
  let r : Fin (n + 1) → ℝ := fun j =>
    (Real.exp ((x j - x k) * e.subtract j) - 1 - (x j - x k) * e.subtract j) +
      (Real.exp ((x j - x k) * e.subtract j) - 1) * e.exp j
  have hw_eq : ∀ j, w j = a j * (1 + ε j + r j) := fun j => by
    dsimp only [w, a, ε, r]
    rw [roundedWeight_eq]
    have hmul : Real.exp ((x j - x k) * (1 + e.subtract j)) =
        Real.exp (x j - x k) * Real.exp ((x j - x k) * e.subtract j) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; ring
  have hdiff_le : ∀ j, |x j - x k| ≤ Δ := fun j => by
    have h1 : x j ≤ x k := hk j
    have h2 : xmin ≤ x j := Finset.inf'_le x (Finset.mem_univ j)
    rw [abs_of_nonpos (by linarith only [h1])]
    linarith only [h2, hΔk]
  have hε_bound : ∀ j, |ε j| ≤ (Δ + 1) * u := fun j => by
    have h1 : |(x j - x k) * e.subtract j| ≤ Δ * u := by
      rw [abs_mul]
      exact mul_le_mul (hdiff_le j) (he_sub j) (abs_nonneg _) hΔ
    have h2 : |e.exp j| ≤ u := he_exp j
    calc |ε j| ≤ |(x j - x k) * e.subtract j| + |e.exp j| := abs_add_le _ _
      _ ≤ Δ * u + u := by linarith only [h1, h2]
      _ = (Δ + 1) * u := by ring
  have hεk_bound : |ε k| ≤ u := by simpa [ε] using he_exp k
  have hr_bound : ∀ j, |r j| ≤ K3 * u ^ 2 := fun j => by
    set t := (x j - x k) * e.subtract j
    have ht : |t| ≤ Δ * u := by
      rw [abs_mul]
      exact mul_le_mul (hdiff_le j) (he_sub j) (abs_nonneg _) hΔ
    have ht1 : |t| ≤ 1 := by linarith only [ht, hΔu]
    have h1 : |Real.exp t - 1 - t| ≤ t ^ 2 := abs_exp_sub_one_sub_le ht1
    have ht2 : t ^ 2 ≤ (Δ * u) ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    have h2 : |Real.exp t - 1| ≤ 2 * Δ * u := by
      have htri : |Real.exp t - 1| ≤ |Real.exp t - 1 - t| + |t| := by
        calc |Real.exp t - 1| = |(Real.exp t - 1 - t) + t| := by congr 1; ring
          _ ≤ |Real.exp t - 1 - t| + |t| := abs_add_le _ _
      have hsq : (Δ * u) ^ 2 ≤ Δ * u := by
        have hΔu_nn : 0 ≤ Δ * u := mul_nonneg hΔ hu0.le
        nlinarith only [hΔu, hΔu_nn]
      linarith only [htri, h1, ht2, ht, hsq]
    have h3 : |(Real.exp t - 1) * e.exp j| ≤ 2 * Δ * u ^ 2 := by
      rw [abs_mul]
      have h4 := mul_le_mul h2 (he_exp j) (abs_nonneg _) (by positivity)
      linarith only [h4]
    calc |r j| ≤ |Real.exp t - 1 - t| + |(Real.exp t - 1) * e.exp j| := abs_add_le _ _
      _ ≤ (Δ * u) ^ 2 + 2 * Δ * u ^ 2 := by linarith only [h1, ht2, h3]
      _ = K3 * u ^ 2 := by dsimp only [K3]; ring
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    dsimp only [w]; rw [roundedWeight_eq]
    have h1 : 0 ≤ 1 + e.exp j := by linarith only [(abs_le.mp (he_exp j)).1, hu_le1]
    exact mul_nonneg (Real.exp_pos _).le h1
  have hw_le : ∀ j, w j ≤ a j * (1 + K1 * u) := fun j => by
    rw [hw_eq j]
    have h1 : ε j ≤ (Δ + 1) * u := (abs_le.mp (hε_bound j)).2
    have h2 : r j ≤ K3 * u ^ 2 := (abs_le.mp (hr_bound j)).2
    have h3 : K3 * u ^ 2 ≤ (Δ + 1) * u := by nlinarith only [hK3u, hu0]
    have h4 : 1 + ε j + r j ≤ 1 + K1 * u := by dsimp only [K1]; linarith only [h1, h2, h3]
    exact mul_le_mul_of_nonneg_left h4 (ha_pos j).le
  let s := roundedSum k w e.addWeight
  let Wsum := ∑ j ∈ Finset.univ.erase k, w j
  have hWsum_nn : 0 ≤ Wsum := Finset.sum_nonneg fun j _ => hw_nn j
  have hWsum_le : Wsum ≤ (1 + K1 * u) * S := by
    calc Wsum ≤ ∑ j ∈ Finset.univ.erase k, a j * (1 + K1 * u) :=
          Finset.sum_le_sum fun j _ => hw_le j
      _ = (1 + K1 * u) * S := by rw [← Finset.sum_mul, mul_comm]
  have hs_bounds : (1 - u) ^ n * Wsum ≤ s ∧ s ≤ (1 + u) ^ n * Wsum := by
    have hb := roundedSum_foldl_bounds k w e.addWeight hu0.le (by linarith only [hu_le1])
      hw_nn he_addW (List.finRange (n + 1))
    rw [countP_ne_finRange, sum_map_finRange_ite] at hb
    simpa only [s, roundedSum_eq] using hb
  let ρsum : ℝ := s - Wsum
  have hρsum : |ρsum| ≤ (n : ℝ) * S * u + K2 * S * u ^ 2 := by
    have hlow : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
      have h := one_add_mul_le_pow (a := -u) (by linarith only [hu_le1]) n
      simpa [sub_eq_add_neg] using h
    have hhigh : (1 + u) ^ n ≤ 1 + (n : ℝ) * u + ((n : ℝ) * u) ^ 2 :=
      one_add_pow_le hu0.le (by linarith only [hnu])
    have h1 : |ρsum| ≤ ((n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2) * Wsum := by
      rw [abs_le]
      constructor
      · have h_lo : -((n : ℝ) * u) * Wsum ≤ s - Wsum := by
          nlinarith only [hs_bounds.1, hlow, hWsum_nn]
        nlinarith only [h_lo, hWsum_nn, sq_nonneg ((n : ℝ) * u)]
      · nlinarith only [hs_bounds.2, hhigh, hWsum_nn]
    have h2 : ((n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2) * Wsum ≤
        ((n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2) * ((1 + K1 * u) * S) :=
      mul_le_mul_of_nonneg_left hWsum_le (by positivity)
    have h3 : ((n : ℝ) * u + (n : ℝ) ^ 2 * u ^ 2) * ((1 + K1 * u) * S) ≤
        (n : ℝ) * S * u + K2 * S * u ^ 2 := by
      have hu_cube : (n : ℝ) ^ 2 * K1 * u ^ 3 * S ≤ (n : ℝ) ^ 2 * K1 * u₀ * S * u ^ 2 := by
        have h3a : u ^ 3 ≤ u₀ * u ^ 2 := by nlinarith only [hu, sq_nonneg u]
        have hnn : 0 ≤ (n : ℝ) ^ 2 * K1 * S := by positivity
        nlinarith only [h3a, hnn]
      dsimp only [K2]
      linarith only [hu_cube]
    linarith only [h1, h2, h3]
  let δS : ℝ := s - S
  have hδS_eq : δS = (∑ j ∈ Finset.univ.erase k, a j * ε j) +
      (∑ j ∈ Finset.univ.erase k, a j * r j) + ρsum := by
    have hW : Wsum - S = (∑ j ∈ Finset.univ.erase k, a j * ε j) +
        (∑ j ∈ Finset.univ.erase k, a j * r j) := by
      dsimp only [Wsum, S]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_eq j]; ring
    dsimp only [δS, ρsum]
    linarith only [hW]
  have hsum_r : |∑ j ∈ Finset.univ.erase k, a j * r j| ≤ K3 * S * u ^ 2 := by
    calc |∑ j ∈ Finset.univ.erase k, a j * r j|
        ≤ ∑ j ∈ Finset.univ.erase k, |a j * r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, a j * (K3 * u ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_pos (ha_pos j)]
          exact mul_le_mul_of_nonneg_left (hr_bound j) (ha_pos j).le
      _ = K3 * S * u ^ 2 := by rw [← Finset.sum_mul]; ring
  have hsum_ε : |∑ j ∈ Finset.univ.erase k, a j * ε j| ≤ (Δ + 1) * S * u := by
    calc |∑ j ∈ Finset.univ.erase k, a j * ε j|
        ≤ ∑ j ∈ Finset.univ.erase k, |a j * ε j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, a j * ((Δ + 1) * u) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_pos (ha_pos j)]
          exact mul_le_mul_of_nonneg_left (hε_bound j) (ha_pos j).le
      _ = (Δ + 1) * S * u := by rw [← Finset.sum_mul]; ring
  have hδS_bound : |δS| ≤ ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * S * u := by
    have h1 : |δS| ≤ |∑ j ∈ Finset.univ.erase k, a j * ε j| +
        |∑ j ∈ Finset.univ.erase k, a j * r j| + |ρsum| := by
      rw [hδS_eq]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have h2 : (K3 + K2) * S * u ^ 2 ≤ (K3 + K2) * u₀ * S * u := by
      have h2a : u ^ 2 ≤ u₀ * u := by nlinarith only [hu, hu0]
      have hnn : 0 ≤ (K3 + K2) * S := by positivity
      nlinarith only [h2a, hnn]
    linarith only [h1, hsum_ε, hsum_r, hρsum, h2]
  have hK32u : (K3 + K2) * u₀ * u ≤ 1 / 4 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hK3u0 : K3 * u₀ ≤ Δ + 1 := by
      have hΔu0 : Δ * u₀ ≤ 1 / 8 := by
        have h1 : Δ ≤ M := by dsimp only [M]; linarith only [hn]
        nlinarith only [h1, hMu0, hu₀]
      have hu0_le : u₀ ≤ 1 / 16 := by nlinarith only [hMu0, hM]
      dsimp only [K3]; nlinarith only [hΔu0, hΔ, hu0_le]
    have hK2u0 : K2 * u₀ ≤ (n : ℝ) + 1 := by
      have hnu0 : (n : ℝ) * u₀ ≤ 1 / 8 := by
        have h1 : (n : ℝ) ≤ M := by dsimp only [M]; linarith only [hΔ]
        nlinarith only [h1, hMu0, hu₀]
      have hK1u0 : K1 * u₀ ≤ 1 / 4 := by
        have h1 : K1 ≤ 2 * M := by dsimp only [K1, M]; linarith only [hn]
        nlinarith only [h1, hMu0, hu₀]
      dsimp only [K2]
      have h1 : (n : ℝ) ^ 2 * u₀ ≤ (n : ℝ) / 8 := by nlinarith only [hnu0, hn]
      have h2 : (n : ℝ) * K1 * u₀ ≤ (n : ℝ) / 4 := by nlinarith only [hK1u0, hn]
      have h3 : (n : ℝ) ^ 2 * K1 * u₀ * u₀ ≤ (n : ℝ) / 32 := by
        calc (n : ℝ) ^ 2 * K1 * u₀ * u₀ = ((n : ℝ) ^ 2 * u₀) * (K1 * u₀) := by ring
          _ ≤ ((n : ℝ) / 8) * (1 / 4) := mul_le_mul h1 hK1u0 (by positivity) (by positivity)
          _ = (n : ℝ) / 32 := by ring
      linarith only [h1, h2, h3, hn]
    have hsum : (K3 + K2) * u₀ ≤ M := by dsimp only [M]; linarith only [hK3u0, hK2u0]
    nlinarith only [hsum, huM, hu0]
  have h1s_pos : (1 / 2) * (1 + S) ≤ 1 + s := by
    have h1 : ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * u ≤ 1 / 2 := by
      have hle : Δ + 1 + (n : ℝ) ≤ M := by dsimp only [M]; linarith only []
      have hlin : (Δ + 1 + (n : ℝ)) * u ≤ 1 / 8 := by nlinarith only [hle, huM, hu0]
      linarith only [hlin, hK32u]
    have h2 : |δS| ≤ (1 / 2) * (1 + S) := by
      have h2a : ((Δ + 1 + (n : ℝ)) + (K3 + K2) * u₀) * S * u ≤ (1 / 2) * S := by
        nlinarith only [h1, hS_nn]
      linarith only [hδS_bound, h2a]
    have h3 := (abs_le.mp h2).1
    dsimp only [δS] at h3
    linarith only [h3]
  rw [norm_softmax_eq x hk]
  have hnorm_pos : 0 < 1 / (1 + S) := by positivity
  rw [div_le_iff₀ hnorm_pos, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm, softmax_eq_shifted x k i, eval_apply]
  have hcast : ((n + 1 : ℕ) : ℝ) + 2 + 2 * Δ = (n : ℝ) + 3 + 2 * Δ := by push_cast; ring
  rw [hcast]
  have hL_core := linear_core_bound (k := k) (i := i) hΔ hu0 hS_nn hS_le hK2
    ha_pos ha_le1 hak rfl hε_bound hεk_bound hsum_ε hρsum (he_div i) (he_addOne i)
  exact coord_error_bound hΔ hu0 hu hS_nn (ha_pos i) (ha_le1 i) h1s_pos
    (hw_eq i) hδS_eq (by dsimp only [δS]; ring) (hε_bound i) (hr_bound i) hsum_r
    hδS_bound (he_div i) (he_addOne i) (by linarith only [(abs_le.mp (he_addOne i)).1, hu_le1])
    hK2 hK3 hK4 hK5 hK6 rfl rfl rfl rfl hL_core

end Cslib.Algorithms.Lean.Numerical.ShiftedSoftmax
