/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace InformationTheory

open Finset Real

/-- **Massey's average-weight bound.** For a nonempty set $C$ of binary words of positive
length $n$, let $p$ be the fraction of ones among all $n|C|$ entries. Then
$|C|\le\exp(nh(p))$, with binary entropy in nats. The bound applies also when $p>1/2$ and
at both endpoints, without any constraint on the maximum individual weight.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §8.1, Lemma 8.1 (Massey), pp. 158–159.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem massey_average_weight_bound {n : ℕ} (hn : 0 < n) (C : Finset (Fin n → Bool))
    (hC : C.Nonempty) :
    let p := (∑ x ∈ C, ((univ.filter fun i => x i = true).card : ℝ)) / (C.card * n)
    (C.card : ℝ) ≤ exp (n * binEntropy p) := by
  classical
  let cnt (b : Bool) := ∑ x ∈ C, ∑ i : Fin n, if x i = b then (1:ℝ) else 0
  let N : ℝ := C.card * n
  let K (b : Bool) := cnt b / N
  have hc : (0:ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr hC)
  have hN : 0 < N := mul_pos hc (Nat.cast_pos.mpr hn)
  have hcnt (b : Bool) : 0 ≤ cnt b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hsum : cnt true + cnt false = N := by
    simp only [cnt, ← sum_add_distrib]
    have h (b : Bool) : (if b = true then (1:ℝ) else 0) + (if b = false then 1 else 0) = 1 := by
      cases b <;> simp
    simp [h,N,nsmul_eq_mul]
  have hK : K true + K false = 1 := by dsimp only [K]; rw [← add_div, hsum, div_self hN.ne']
  have hpos {x} (hx : x ∈ C) (i : Fin n) : 0 < K (x i) := by
    apply div_pos _ hN
    exact lt_of_lt_of_le (show (0:ℝ) < if x i = x i then 1 else 0 by simp)
      ((single_le_sum (f := fun j => if x j = x i then (1:ℝ) else 0) (fun _ _ => by positivity)
          (mem_univ i)).trans (single_le_sum (f := fun y => ∑ j, if y j = x i then (1:ℝ) else 0)
            (fun _ _ => sum_nonneg fun _ _ => by positivity) hx))
  let W (x : Fin n → Bool) := ∏ i, K (x i)
  have hW : ∑ x ∈ C, W x ≤ 1 := calc
    _ ≤ ∑ x, W x := sum_le_sum_of_subset_of_nonneg (subset_univ C)
      (fun x _ _ => prod_nonneg fun _ _ => div_nonneg (hcnt _) hN.le)
    _ = 1 := by simp only [W, ← Fintype.prod_sum, Fintype.sum_bool, hK, prod_const_one]
  have hlog : ∑ x ∈ C, log (W x) = cnt true * log (K true) + cnt false * log (K false) := by
    simp only [cnt, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [show log (W x) = ∑ i, log (K (x i)) from log_prod fun i _ => (hpos hx i).ne']
    apply sum_congr rfl
    intro i _; cases x i <;> simp
  have hwpos {x} (hx : x ∈ C) : 0 < W x := prod_pos fun i _ => hpos hx i
  have hG := sum_le_sum (s := C) fun x hx => log_le_sub_one_of_pos (mul_pos hc (hwpos hx))
  change ∑ x ∈ C, log (C.card * W x) ≤ ∑ x ∈ C, (C.card * W x - 1) at hG
  rw [sum_congr rfl (fun x hx => log_mul hc.ne' (hwpos hx).ne'),
    sum_add_distrib, hlog, sum_sub_distrib, ← mul_sum] at hG
  simp only [sum_const, nsmul_eq_mul, mul_one] at hG
  have hKt : cnt true = N * K true := by dsimp only [K]; field_simp
  have hKf : cnt false = N * K false := by dsimp only [K]; field_simp
  have hE : N * binEntropy (K true) = -(cnt true * log (K true) + cnt false * log (K false)) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - K true = K false by linarith,
      negMulLog, negMulLog, hKt, hKf]; ring
  have hfinal : log C.card ≤ n * binEntropy (K true) := by
    apply le_of_mul_le_mul_left _ hc
    dsimp only [N] at hE
    nlinarith only [hE, hG, mul_le_mul_of_nonneg_left hW hc.le]
  dsimp only
  apply (log_le_iff_le_exp hc).mp
  simpa only [K, cnt, N, sum_boole] using hfinal

end InformationTheory
