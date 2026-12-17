/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.GallagerExponent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Fin

namespace InformationTheory

open Finset Real
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private lemma rank_budget (N : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (∑ i : Fin N, (1-z)*(z/2)^(Nat.log 2 (i.val+1))) ≤ 1 := by
  classical
  let l := fun i : Fin N => Nat.log 2 (i.val+1)
  have hb (k) : (univ.filter (fun i : Fin N => l i = k)).card ≤ 2^k := by
    have h := card_le_card_of_injOn (t := Ico (2^k) (2^(k+1))) (fun i : Fin N => i.val+1)
      (s := univ.filter (fun i => l i = k)) (fun i hi => ?_)
      (fun i _ j _ h => Fin.ext (Nat.add_right_cancel h))
    · rw [Nat.card_Ico,pow_succ] at h
      omega
    · have e := (mem_filter.mp hi).2
      exact mem_Ico.mpr ⟨e ▸ Nat.pow_log_le_self 2 (Nat.succ_ne_zero i.val),
        e ▸ Nat.lt_pow_succ_log_self (by decide) (i.val+1)⟩
  have hm : ∀ i ∈ (univ : Finset (Fin N)), l i ∈ range (N+1) := fun i _ =>
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans i.isLt))
  rw [← sum_fiberwise_of_maps_to' hm (fun k => (1-z)*(z/2)^k)]
  calc _ ≤ ∑ k ∈ range (N+1), (1-z)*z^k := by
         apply sum_le_sum; intro k _; rw [sum_const,nsmul_eq_mul]
         calc _ ≤ ((2:ℝ)^k)*((1-z)*(z/2)^k) := by
                gcongr; exact_mod_cast hb k
              _ = _ := by rw [div_pow]; field_simp
       _ ≤ _ := by rw [← mul_sum,mul_comm,geom_sum_mul_neg]; linarith [pow_nonneg hz.le (N+1)]

/-- **Mean length of the optimal one-to-one binary code.** Number the symbols of a finite
source from zero in order of nonincreasing mass. Assign the binary words in order of length,
starting with the empty word. Its expected length does not exceed entropy in bits, and the
saving over entropy is at most $\log_2(e(1+H))$. No prefix condition is imposed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.1, Theorem 10.2(1) for the lengths and Theorem 10.3, (10.2),
pp. 199–200, finite-alphabet case.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem rank_code_mean_length {N : ℕ} (p : PMF (Fin N)) (hord : Antitone p) :
    let L := ∑ i, (p i).toReal * (Nat.log 2 (i.val+1) : ℝ)
    let H := shannonEntropy p
    H - logb 2 (exp 1 * (1+H)) ≤ L ∧ L ≤ H := by
  classical
  intro L H
  let l := fun i : Fin N => Nat.log 2 (i.val+1)
  let w := fun i => (p i).toReal
  have hmass : ∑ i, w i = 1 := sum_toReal_eq_one p
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hh : H * log 2 = ∑ i, negMulLog (w i) := div_mul_cancel₀ _ h2.ne'
  have L0 : 0 ≤ L := sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have upper : L ≤ H := by
    apply (mul_le_mul_iff_left₀ h2).mp
    rw [hh]; dsimp only [L]; rw [sum_mul]; apply sum_le_sum; intro i _
    by_cases h : p i = 0
    · simp [w,h]
    have pw : 0 < w i := ENNReal.toReal_pos h (p.apply_ne_top i)
    have mass : ((i.val+1:ℕ):ℝ) * w i ≤ 1 := calc
      _ = ∑ _j ∈ Iic i, w i := by simp [Fin.card_Iic,nsmul_eq_mul]
      _ ≤ ∑ j ∈ Iic i, w j := sum_le_sum fun j hj => ENNReal.toReal_mono (p.apply_ne_top _)
        (hord (mem_Iic.mp hj))
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => ENNReal.toReal_nonneg).trans_eq hmass
    have powle : (2:ℝ)^l i ≤ ((i.val+1:ℕ):ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero i.val)
    have hlog := log_le_log (mul_pos (pow_pos (by norm_num) _) pw)
      ((mul_le_mul_of_nonneg_right powle pw.le).trans mass)
    rw [log_mul (by positivity) pw.ne',log_pow,log_one] at hlog
    change w i * (l i : ℝ) * log 2 ≤ negMulLog (w i)
    rw [negMulLog]; nlinarith [mul_nonpos_of_nonneg_of_nonpos pw.le hlog]
  refine ⟨?_,upper⟩
  have H0 : 0 ≤ H := shannonEntropy_nonneg p
  rw [logb, log_mul (exp_pos _).ne' (by positivity), log_exp]
  apply (mul_le_mul_iff_left₀ h2).mp
  rw [sub_mul, div_mul_cancel₀ _ h2.ne']
  rcases H0.eq_or_lt with he | he
  · rw [← he]; simp; nlinarith [mul_nonneg L0 h2.le]
  let z := H/(1+H)
  have hz : 0 < z := div_pos he (by positivity)
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let q := fun i : Fin N => (1-z)*(z/2)^l i
  have qpos (i) : 0 < q i := mul_pos (sub_pos.mpr hz') (pow_pos (by positivity) _)
  have gibbs (i) : negMulLog (w i) ≤ -(w i*log (q i)) + q i - w i := by
    by_cases h : w i = 0
    · simp [h,(qpos i).le]
    have pos : 0 < w i := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h)
    have ht := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (qpos i) pos)) pos.le
    rw [log_div (qpos i).ne' h] at ht
    rw [sub_mul (q i/w i) 1,div_mul_cancel₀ _ h,one_mul] at ht
    rw [negMulLog]; linarith
  have hg := sum_le_sum (s := univ) fun i _ => gibbs i
  rw [← hh,sum_sub_distrib,sum_add_distrib,sum_neg_distrib,hmass] at hg
  have lg (i) : w i*log (q i) = w i*log (1-z) + (w i*l i)*(log z-log 2) := by
    rw [show log (q i) = log (1-z) + (l i:ℝ)*(log z-log 2) by
      simp [q,log_mul (sub_pos.mpr hz').ne' (pow_pos (by positivity : 0 < z/2) _).ne',
        log_pow,log_div hz.ne' (by norm_num : (2:ℝ) ≠ 0)]]; ring
  simp_rw [lg] at hg; rw [sum_add_distrib,← sum_mul,← sum_mul,hmass,one_mul] at hg
  have hb : ∑ i, q i ≤ 1 := rank_budget _ hz hz'
  have lz : log (1-z) = -log (1+H) := by
    rw [show 1-z = (1+H)⁻¹ by dsimp [z]; field_simp; ring,log_inv]
  have inv : z⁻¹ = 1 + 1/H := by dsimp [z]; field_simp; ring
  have hzlog := one_sub_inv_le_log_of_pos hz; rw [inv] at hzlog
  have hprod := mul_le_mul_of_nonneg_right hzlog he.le
  have prod : (1/H)*H = 1 := by field_simp
  have hln := log_nonpos hz.le hz'.le
  have hu := mul_le_mul_of_nonpos_right upper hln
  change H * log 2 ≤ -(log (1-z) + L*(log z-log 2)) + ∑ i, q i - 1 at hg
  rw [lz] at hg; nlinarith

end InformationTheory
