/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Maximal entropy per unit time for variable-duration symbols.** Let $A$ be a nonempty finite
alphabet in which letter $i$ has duration $l_i>0$. There is a real $b\ge0$ for which the masses
$q_i=2^{-b l_i}$ sum to one, and $b$ is the only real number $t$ with $\sum_i 2^{-t l_i}=1$. For
every probability law $p$ on $A$ ($p_i\ge0$, $\sum_i p_i=1$), let its rate be its Shannon entropy
in bits, $-\sum_i p_i\log_2 p_i$ with the convention $0\log_2 0=0$, divided by its mean duration
$\sum_i p_i l_i$. Then the rate is at most $b$, with equality exactly when $p=q$. This is an
optimisation over single-symbol laws only: no limit of sequence counts and no operational coding
theorem is stated.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003), Exercise 6.18, equations (6.15)–(6.19), and §17.6, equation (17.21)
(not read; unverified).

Source: G. Böcherer and R. Mathar, *Matching Dyadic Distributions to Channels*,
arXiv:1009.3751v4 (2010), §IV, (26), (28)–(30), give the unrestricted entropy rate for
positive symbol weights, the capacity equation and the maximizing law. The base-two uniqueness
statements and the singleton case with zero capacity are explicit here.
<https://arxiv.org/pdf/1009.3751> The statement and proof here are this formalization's own. -/
public theorem variable_duration_capacity {A : Type*} [Fintype A] [Nonempty A] (l : A → ℝ)
    (hl : ∀ i, 0 < l i) : ∃ b : ℝ, 0 ≤ b ∧
      (∑ i, (2:ℝ)^(-b * l i)) = 1 ∧ (∀ t : ℝ, (∑ i, (2:ℝ)^(-t * l i)) = 1 → t = b) ∧
      ∀ p : A → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        let rate := (∑ i, -(p i * logb 2 (p i))) / ∑ i, p i * l i
        rate ≤ b ∧ (rate = b ↔ ∀ i, p i = (2:ℝ)^(-b * l i)) := by
  classical
  let Z := fun t : ℝ => ∑ i, (2:ℝ)^(-t*l i)
  obtain ⟨j,_,hmin⟩ := exists_min_image (univ : Finset A) l univ_nonempty
  let n := (Fintype.card A : ℝ)
  have n1 : 1 ≤ n := by
    dsimp [n]; exact_mod_cast (show 1 ≤ Fintype.card A from Fintype.card_pos)
  have np : 0 < n := by linarith
  let t := logb 2 n / l j
  have t0 : 0 ≤ t := div_nonneg (logb_nonneg (by norm_num) n1) (hl _).le
  have term (i) : (2:ℝ)^(-t*l i) ≤ 1/n := by
    rw [← rpow_logb (b := 2) (by norm_num) (by norm_num) np,one_div,← rpow_neg (by norm_num)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have e : t*l j = logb 2 n := div_mul_cancel₀ _ (hl j).ne'
    nlinarith [mul_le_mul_of_nonneg_left (hmin i (mem_univ _)) t0]
  have high : Z t ≤ 1 := (sum_le_sum (s := univ) (fun i _ => term i)).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul]; change n*(1/n) = 1; field_simp)
  have low : 1 ≤ Z 0 := by simpa [Z,n] using n1
  have cont : Continuous Z := by dsimp [Z]; fun_prop
  obtain ⟨b,hb,hn⟩ := intermediate_value_Icc' t0 cont.continuousOn ⟨high,low⟩
  have anti : StrictAnti Z := fun u v h => sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith [hl i, mul_pos (sub_pos.mpr h) (hl i)]))
  refine ⟨b,hb.1,hn,fun t h => anti.injective (h.trans hn.symm),?_⟩
  intro p hp pn rate
  let q := fun i => (2:ℝ)^(-b*l i)
  have qpos i : 0 < q i := rpow_pos_of_pos (by norm_num) _
  have qs : ∑ i, q i = 1 := hn
  have T : 0 < ∑ i, p i*l i := by
    by_contra! nonpos
    have e (i) : p i*l i = 0 := (mul_nonneg (hp i) (hl i).le).antisymm'
      ((single_le_sum (fun j (_ : j ∈ univ) => mul_nonneg (hp j) (hl j).le)
        (mem_univ i)).trans nonpos)
    have z (i) : p i = 0 := (mul_eq_zero.mp (e i)).resolve_right (hl i).ne'
    simp [z] at pn
  have L : 0 < log 2 := log_pos (by norm_num)
  let delta := fun i => q i*klFun (p i/q i)
  have d0 i : 0 ≤ delta i := mul_nonneg (qpos i).le (klFun_nonneg (div_nonneg (hp i) (qpos i).le))
  have atom i : delta i = log 2*(p i*logb 2 (p i)+b*(p i*l i))-p i+q i := by
    by_cases z : p i = 0
    · simp [delta,z,klFun]
    · have e : log (q i) = (-b*l i)*log 2 := log_rpow (by norm_num) _
      dsimp only [delta,klFun,logb]; rw [log_div z (qpos i).ne',e]
      field_simp [(qpos i).ne',L.ne']; ring
  have identity : ∑ i, delta i = (b-rate)*((∑ i, p i*l i)*log 2) := by
    simp_rw [atom]; simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,pn,qs]
    dsimp only [rate]; rw [sum_neg_distrib]; field_simp [T.ne']; ring
  have pos := mul_pos T L
  have gap : 0 ≤ b-rate := nonneg_of_mul_nonneg_left (identity ▸ (sum_nonneg fun i _ => d0 i)) pos
  refine ⟨by linarith,?_⟩
  constructor
  · intro eq i
    have sz : ∑ i, delta i = 0 := by rw [identity,eq,sub_self,zero_mul]
    have z : delta i = 0 := (d0 i).antisymm' ((single_le_sum (fun j (_ : j ∈ univ) => d0 j)
      (mem_univ i)).trans_eq sz)
    exact (div_eq_one_iff_eq (qpos i).ne').mp
      ((klFun_eq_zero_iff (div_nonneg (hp i) (qpos i).le)).mp
      ((mul_eq_zero.mp z).resolve_left (qpos i).ne'))
  · intro eq
    have z i : delta i = 0 := by simp [delta, show p i = q i from eq i,(qpos i).ne',klFun_one]
    have hh := identity; simp only [z,sum_const_zero] at hh
    linarith [(mul_eq_zero.mp hh.symm).resolve_right pos.ne']

end InformationTheory
