/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Filter
open scoped Topology

/-- **Contiguity to uniform words forces full entropy rate.**
Let $p_n$ be any law on words of length $n$ over a fixed nonempty finite alphabet of size
$d$. Assume that whenever a sequence of sets of words occupies a vanishing fraction of each
alphabet power, its probability under $p_n$ vanishes too. Then $H(p_n)/n$ tends to $\log d$
as $n$ grows, with entropy in nats and zero-mass terms omitted. Stationarity, independence
and convergence to uniformity in total variation are not required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.34(a), p. 181, which states
$H(P_n) = n\log|\mathcal X| + o(n)$ for laws $P_n$ contiguous to the uniform laws $Q_n$ on
$\mathcal X^n$; dividing by $n$ gives the limit above. The book poses this as an exercise without
a proof; the proof is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_contiguity_entropy {X : Type*} [Fintype X] [Nonempty X]
    (p : (n : ℕ) → (Fin n → X) → ℝ) (hp : ∀ n x, 0 ≤ p n x) (pn : ∀ n, ∑ x, p n x = 1)
    (cont : ∀ S : (n : ℕ) → Finset (Fin n → X),
      Tendsto (fun n => ((S n).card : ℝ) / (Fintype.card X : ℝ) ^ n) atTop (𝓝 0) →
      Tendsto (fun n => ∑ x ∈ S n, p n x) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x, -p n x * log (p n x)) / (n : ℝ)) atTop (𝓝 (log (Fintype.card X))) := by
  classical
  let d : ℝ := Fintype.card X
  let H := fun n => ∑ x, -p n x*log (p n x)
  have dp : 0<d := Nat.cast_pos.mpr Fintype.card_pos
  have L : 0≤log d := log_nonneg (by dsimp [d]; exact_mod_cast Fintype.card_pos (α := X))
  have card n : (Fintype.card (Fin n → X) : ℝ)=d^n := by simp [d]
  have ident n x : p n x*log (p n x*d^n)=p n x*log (p n x)+p n x*((n:ℝ)*log d) := by
    rcases (hp n x).eq_or_lt with e|e
    · simp [← e]
    · rw [log_mul e.ne' (pow_pos dp _).ne',log_pow]; ring
  have gap n : (∑ x, p n x*log (p n x*d^n))=(n:ℝ)*log d-H n := by
    simp_rw [ident,sum_add_distrib,← sum_mul,pn,one_mul]
    dsimp only [H]
    simp only [neg_mul,sum_neg_distrib]
    ring
  have un n : (∑ _ : Fin n → X, 1/d^n)=1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,card]
    field_simp
  have upper n : H n ≤ (n:ℝ)*log d := by
    have g := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ (p n) (fun _ => 1/d^n)
      (fun x _ => hp _ _) (fun _ _ => one_div_pos.mpr (pow_pos dp _))
    rw [pn,un,div_one,log_one,mul_zero] at g; simp only [one_div,div_inv_eq_mul,gap] at g; linarith
  change Tendsto (fun n => H n/(n:ℝ)) atTop (𝓝 (log d)); apply tendsto_order.mpr; constructor
  · intro l hl
    let ε := (log d-l)/2; have ep : 0<ε := by dsimp [ε]; linarith
    let S := fun (n : ℕ) => univ.filter fun x : Fin n → X => exp ((n:ℝ)*ε) < p n x*d^n
    have cap n : ((S n).card:ℝ)/d^n ≤ exp (-((n:ℝ)*ε)) := by
      have cond x (hx : x ∈ S n) : exp ((n:ℝ)*ε)/d^n ≤ p n x :=
        (div_le_iff₀ (pow_pos dp _)).mpr (le_of_lt (mem_filter.mp hx).2)
      have le := (sum_le_sum (s := S n) cond).trans (sum_le_univ_sum_of_nonneg fun x => hp n x)
      rw [pn,sum_const,nsmul_eq_mul] at le; rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
      linarith [show ((S n).card:ℝ)/d^n*exp ((n:ℝ)*ε)=((S n).card:ℝ)*(exp ((n:ℝ)*ε)/d^n) by ring]
    have lim : Tendsto (fun n => ((S n).card:ℝ)/d^n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ep))
        (fun n => div_nonneg (Nat.cast_nonneg _) (pow_pos dp _).le) cap
    have small :=
      ((cont S lim).mul_const (log d)).eventually_lt_const (show 0*log d<ε by simpa using ep)
    filter_upwards [small,eventually_gt_atTop 0] with n hn hn0
    have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn0
    have atom x : p n x*log (p n x*d^n) ≤ p n x*((n:ℝ)*ε)+
        (if x ∈ S n then p n x else 0)*((n:ℝ)*log d) := by
      rcases (hp n x).eq_or_lt with e|e
      · simp [← e]
      · by_cases h : x ∈ S n
        · simp only [h,↓reduceIte]
          rw [ident]
          have ple : p n x ≤ 1 := (pn n) ▸
            single_le_sum (s := univ) (fun j _ => hp n j) (mem_univ x)
          have lg := log_nonpos e.le ple; nlinarith [mul_nonpos_of_nonneg_of_nonpos e.le lg,
            mul_nonneg e.le (mul_pos n0 ep).le]
        · simp only [h,↓reduceIte,zero_mul,add_zero]; apply mul_le_mul_of_nonneg_left _ e.le
          apply (log_le_iff_le_exp (mul_pos e (pow_pos dp _))).mpr
          exact le_of_not_gt fun lt => h (mem_filter.mpr ⟨mem_univ _,lt⟩)
    have total := sum_le_sum (s := univ) fun x _ => atom x
    rw [gap,sum_add_distrib,← sum_mul,← sum_mul,pn,one_mul] at total
    have sel : (∑ x, if x ∈ S n then p n x else 0)=∑ x ∈ S n, p n x := by simp
    rw [sel] at total; apply (lt_div_iff₀ n0).mpr
    change (∑ x ∈ S n, p n x)*log d < ε at hn
    have el : 2*ε=log d-l := by dsimp [ε]; ring
    nlinarith [mul_lt_mul_of_pos_left hn n0]
  · intro r hr; filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith [upper n]) |>.trans_lt hr

end InformationTheory
