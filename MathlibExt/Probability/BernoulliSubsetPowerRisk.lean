/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Risk of shared-sample Bernoulli power estimates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan estimates a mean and uses covariance expansions. Here the target is a nonlinear
power and the overlapping product statistics are not independent.
-/

@[expose] public section
namespace MathlibExt.Probability.BernoulliSubsetPowerRisk
open Finset
variable {I H : Type*} [Fintype I] [Fintype H] [DecidableEq I]

/-- **Weight of a binary sample.** Each coordinate has the same success probability
and the coordinates are independent. The empty sample has weight one. The experiment is
sampled once and reused by every subset statistic, not resampled from subset to subset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan uses random oracle samples. This finite product experiment fixes the joint law
needed when many products reuse the same draws. -/
noncomputable def mass (p : ℝ) (x : I → Bool) := ∏ i,if x i then p else 1-p

/-- **Value of an all-success subset.** A subset contributes one exactly when every
position in it is true and zero otherwise. Empty subsets therefore contribute one. The
estimator averages these values with weights supplied by the user.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. The source averages individual scores. The constituent statistics here are products on
possibly overlapping coordinate sets. -/
def hit (S : Finset I) (x : I → Bool) : ℝ := if ∀ i ∈ S,x i=true then 1 else 0

/-- **Risk and equality criterion for estimating a success power.** Every subset has
size $k$ and the nonnegative weights sum to one. The weighted mean estimates $p^k$ without
bias. Its raw second moment is the weighted sum of $p$ raised to the size of each pair's
union. Its variance is therefore at most that of one all-success subset. For $0<p<1$ it
matches that single-subset variance precisely when all positive-weight indices name the
same subset. Repeating one subset under multiple indices need not improve precision.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan exploits vanishing cross terms for sample averages. These cross terms generally do
not vanish and their exact values are determined by the overlap pattern. -/
theorem risk (p : ℝ) (hp : 0 < p) (lt : p < 1) (S : H → Finset I) (k : ℕ)
    (size : ∀ h, (S h).card = k) (w : H → ℝ) (nn : ∀ h, 0 ≤ w h) (sw : ∑ h, w h = 1) :
    let Y := fun x ↦ ∑ h,w h*hit (S h) x
    let moment := ∑ x,mass p x*(Y x)^2
    (∑ x,mass p x*Y x)=p^k ∧ moment=(∑ h,∑ j,(w h*w j)*p^((S h ∪ S j).card)) ∧
      moment ≤ p^k ∧ (moment=p^k ↔ ∀ h j,0<w h → 0<w j → S h=S j) := by
  classical
  intro Y moment
  have marginal (T : Finset I) : (∑ x,mass p x*hit T x)=p^T.card := by
    let v := fun i (b : Bool) ↦ if i ∈ T ∧ b=false then (0:ℝ) else if b then p else 1-p
    have term (x : I → Bool) : mass p x*hit T x=∏ i,v i (x i) := by
      by_cases all : ∀ i ∈ T,x i=true
      · simp only [hit,ite_eq_left all,mul_one,mass]; apply prod_congr rfl; intro i _
        by_cases m : i ∈ T <;> simp [v,m,all]
      · simp only [hit,ite_eq_right all,mul_zero]; symm; push Not at all
        obtain ⟨i,hi,b⟩ := all; exact prod_eq_zero (mem_univ i) (by cases h : x i <;> simp_all [v])
    have row i : (∑ b,v i b)=if i ∈ T then p else 1 := by
      by_cases m : i ∈ T <;> simp [v,m]
    simp_rw [term]; rw [← Fintype.prod_sum v]; simp_rw [row]
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]; simp
  have joint (A B : Finset I) x : hit A x*hit B x=hit (A ∪ B) x := by
    simp only [hit,forall_mem_union]; split_ifs <;> simp_all
  have mean : (∑ x,mass p x*Y x)=p^k := by
    dsimp [Y]; simp_rw [mul_sum]; rw [sum_comm]
    simp_rw [mul_left_comm (mass p _) (w _) _,← mul_sum,marginal,size]
    rw [← sum_mul,sw,one_mul]
  have sqY x : (Y x)^2=∑ h,∑ j,(w h*w j)*hit (S h ∪ S j) x := by
    dsimp [Y]; rw [sq,sum_mul]; apply sum_congr rfl; intro h _; rw [mul_sum]
    apply sum_congr rfl; intro j _; rw [← joint]; ring
  have form : moment=∑ h,∑ j,(w h*w j)*p^((S h ∪ S j).card) := by
    dsimp only [moment]; simp_rw [sqY,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro h _; rw [sum_comm]
    apply sum_congr rfl; intro j _
    simp_rw [mul_left_comm (mass p _) (w h*w j) _,← mul_sum,marginal]
  let g := fun h j ↦ (w h*w j)*(p^k-p^((S h ∪ S j).card))
  have ge h j : k ≤ (S h ∪ S j).card := (size h).symm ▸ card_le_card subset_union_left
  have non h j : 0 ≤ g h j := mul_nonneg (mul_nonneg (nn _) (nn _))
    (sub_nonneg.mpr (pow_le_pow_of_le_one hp.le lt.le (ge h j)))
  have gap : (∑ h,∑ j,g h j)=p^k-moment := by
    simp only [g,mul_sub,sum_sub_distrib]; rw [← form]; congr 1
    simp_rw [mul_assoc,← mul_sum,← sum_mul,sw,one_mul]
  have le : 0 ≤ ∑ h,∑ j,g h j := sum_nonneg fun h _ ↦ sum_nonneg fun j _ ↦ non h j
  refine ⟨mean,form,by linarith,⟨?_,?_⟩⟩
  · intro eq h j l r; rw [eq,sub_self] at gap
    have zs := (sum_eq_zero_iff_of_nonneg (fun h _ ↦ sum_nonneg (fun j _ ↦ non h j))).mp
      gap h (mem_univ _)
    have pair := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non h j)).mp zs j (mem_univ _)
    have same := sub_eq_zero.mp ((mul_eq_zero.mp pair).resolve_left (mul_pos l r).ne')
    have sz : (S h ∪ S j).card=k := by
      by_contra! ne
      have := pow_lt_pow_right_of_lt_one₀ hp lt (lt_of_le_of_ne (ge h j) (Ne.symm ne)); linarith
    have a := eq_of_subset_of_card_le (subset_union_left (s₁ := S h) (s₂ := S j))
      (sz.le.trans_eq (size h).symm)
    have b := eq_of_subset_of_card_le (subset_union_right (s₁ := S h) (s₂ := S j))
      (sz.le.trans_eq (size j).symm)
    exact a.trans b.symm
  · intro tied; have z h j : g h j=0 := by
      by_cases l : w h=0; · simp [g,l]
      by_cases r : w j=0; · simp [g,r]
      simp [g,tied h j (lt_of_le_of_ne (nn h) (Ne.symm l)) (lt_of_le_of_ne (nn j) (Ne.symm r)),size]
    simp_rw [z,sum_const_zero] at gap; linarith

end MathlibExt.Probability.BernoulliSubsetPowerRisk
