/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real Filter
open scoped Topology

/-- **Converse in terms of average bit error.** Let a uniform $k$-bit message, $k\ge1$, be
transmitted and decoded. Write $p_y$ for the law of the finite observation, $K_y$ for the
posterior message law and $d(y)$ for the decoded word. Random decisions can be included in the
observation. Let $e$ count incorrect bits in expectation divided by $k$. Then the mutual
information between message and observation is at least $k(\log 2-h(e))$ nats, where $h$ is
binary entropy in nats. No independence between decoded bits is assumed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.6, Theorem 19.21 and its proof, pp. 390–391, for the information lower
bound before maximizing over channel inputs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bit_error_information_converse {Y : Type*} [Fintype Y] {k : ℕ} (hk : 0 < k)
    (p : Y → ℝ) (K : Y → (Fin k → Bool) → ℝ) (d : Y → Fin k → Bool) (hp : ∀ y, 0 ≤ p y)
    (pn : ∑ y, p y = 1) (hK : ∀ y m, 0 ≤ K y m) (kn : ∀ y, ∑ m, K y m = 1)
    (uniform : ∀ m, ∑ y, p y * K y m = 1 / (2 : ℝ) ^ k) :
    let errors := fun y (m : Fin k → Bool) => (univ.filter fun i => m i ≠ d y i).card
    let e := (∑ y, p y * ∑ m, K y m * errors y m) / k
    let I := ∑ y, p y * ∑ m, K y m * log (K y m / ∑ z, p z * K z m)
    (k:ℝ) * (log 2 - binEntropy e) ≤ I := by
  classical
  intro errors e I
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have cnt y m : (errors y m:ℝ) = ∑ i, if m i = d y i then 0 else (1:ℝ) := by
    simp [errors,card_filter,ite_not]
  have e0 : 0 ≤ e := div_nonneg (sum_nonneg fun y _ => mul_nonneg (hp _)
    (sum_nonneg fun m _ => mul_nonneg (hK _ _) (Nat.cast_nonneg _))) kp.le
  have e1 : e ≤ 1 := by
    apply (div_le_one kp).mpr
    have h (y m) : (errors y m:ℝ) ≤ k := by
      exact_mod_cast (card_filter_le _ _).trans_eq (Fintype.card_fin k)
    calc _ ≤ ∑ y, p y*∑ m, K y m*(k:ℝ) := sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (h y m) (hK y m)) (hp y)
         _ = _ := by simp_rw [← sum_mul,kn,one_mul]; rw [← sum_mul,pn,one_mul]
  let L := fun t : ℝ => e*log t+(1-e)*log (1-t)
  have bound t (ht : t ∈ Set.Ioo 0 1) : (k:ℝ)*(log 2+L t) ≤ I := by
    let a := fun (y : Y) (i : Fin k) (v : Bool) => if v = d y i then 1-t else t
    let Q := fun y (m : Fin k → Bool) => ∏ i, a y i (m i)
    have a0 y i v : 0 < a y i v := by dsimp [a]; split <;> linarith [ht.1,ht.2]
    have q0 y m : 0 < Q y m := prod_pos fun i _ => a0 _ _ _
    have qn y : ∑ m, Q y m = 1 := by
      dsimp only [Q]; rw [← Fintype.prod_sum]; apply prod_eq_one; intro i _
      cases h : d y i <;> simp [a,h]
    have gibbs y : (∑ m, K y m*log (Q y m)) ≤ ∑ m, K y m*log (K y m) := by
      have h (m) : K y m*log (Q y m)-K y m*log (K y m) ≤ Q y m-K y m := by
        rcases (hK y m).eq_or_lt with z | z
        · simp [← z,(q0 _ _).le]
        have g := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (q0 y m) z)) z.le
        rw [log_div (q0 _ _).ne' z.ne',sub_mul (Q y m/K y m) 1,div_mul_cancel₀ _ z.ne',one_mul] at g
        linarith
      have hh := sum_le_sum (s := univ) fun m _ => h m
      simp only [sum_sub_distrib,qn,kn,sub_self] at hh; linarith
    have model y m : log (Q y m) = (errors y m:ℝ)*(log t-log (1-t))+(k:ℝ)*log (1-t) := by
      rw [cnt,sum_mul,show (k:ℝ)*log (1-t) = ∑ _ : Fin k, log (1-t) by simp,← sum_add_distrib]
      dsimp only [Q]; rw [log_prod fun i _ => (a0 _ _ _).ne']; apply sum_congr rfl
      intro i _; dsimp only [a]; split <;> simp
    have side (y m) : K y m*log (K y m/(1/(2:ℝ)^k)) = K y m*log (K y m)+K y m*((k:ℝ)*log 2) := by
      by_cases z : K y m=0
      · simp [z]
      · rw [div_div_eq_mul_div,div_one,log_mul z (by positivity),log_pow]; ring
    have avg := sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (gibbs y) (hp y)
    simp_rw [model,mul_add,← mul_assoc,sum_add_distrib,← sum_mul,kn,one_mul] at avg
    dsimp only [I]
    simp_rw [uniform,side,sum_add_distrib,← sum_mul,kn,one_mul,mul_add,sum_add_distrib,
      ← sum_mul,pn,one_mul]
    have en : (∑ y, p y*∑ m, K y m*(errors y m:ℝ)) = e*k := (div_mul_cancel₀ _ kp.ne').symm
    simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul,pn,one_mul,en] at avg
    dsimp only [L]; linarith
  have cont : ContinuousAt L e := by
    rcases e0.eq_or_lt with z | z
    · dsimp [L]; rw [← z]; simp only [zero_mul,sub_zero,one_mul,zero_add]
      fun_prop (disch := norm_num)
    rcases e1.eq_or_lt with u | u
    · dsimp [L]; rw [u]; simp
    · dsimp [L]; fun_prop (disch := first | exact z.ne' | linarith)
  let t := fun s : ℝ => (1-s)*e+s/2
  have lim : Tendsto t (𝓝[>] 0) (𝓝 e) := by
    have c : Continuous t := by dsimp [t]; fun_prop
    simpa [t] using c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)))
  have lim' := (cont.tendsto.comp lim).const_add (log 2) |>.const_mul (k:ℝ)
  have h : (k:ℝ)*(log 2+L e) ≤ I := le_of_tendsto lim' (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))]
      with s hs hu
    apply bound; change 0 < s at hs; change s < 1 at hu; dsimp [t]; constructor <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) e0,
        mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr e1)])
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]; dsimp only [L] at h; linarith

end InformationTheory
