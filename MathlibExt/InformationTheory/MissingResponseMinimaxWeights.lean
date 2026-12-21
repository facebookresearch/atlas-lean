/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Minimax shrinkage of inverse response weights for a bounded total.**
Let $0<e_i\le1$, $B_i\ge0$ and $s_i>0$, and for weights $c\in[0,1]^I$ and means $\theta$ put
$R(c,\theta)=\bigl(\sum_i(1-c_i)\theta_i\bigr)^2+\sum_i c_i^2\bigl(s_i+(1-e_i)\theta_i^2\bigr)/e_i$.
Over $|\theta_i|\le B_i$, $R(c,\cdot)$ is maximized at $\theta=B$. Write
$v_i=(s_i+(1-e_i)B_i^2)/e_i>0$. Among weights in $[0,1]^I$, the rule $c_i=\min(1,tB_i/v_i)$ with
$t=\sum_i B_i(1-c_i)$ minimizes the worst case $R(c,B)$: such a level exists, the minimizer is
unique, and the excess of any other weights dominates their $v$-weighted squared distance from it.

Motivation, not derived here: for independent responses observed with probabilities $e_i$, with
means $\theta_i$ and conditional variances $s_i$, multiplying each observed value by $c_i/e_i$
gives an estimator of $\sum_i\theta_i$ whose quadratic risk has this form under suitable
independence assumptions; the declaration states $R$ directly and does not derive it.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, pp. 561–564 (minimax risk).
Proved here: the least favorable mean and the optimal bounded response weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem missing_response_minimax_weights {I : Type*} [Fintype I] (e B s : I → ℝ)
    (he : ∀ i, e i ∈ Set.Ioc 0 1) (hB : ∀ i, 0 ≤ B i) (hs : ∀ i, 0 < s i) :
    let ok := fun c : I → ℝ => ∀ i,c i ∈ Set.Icc 0 1
    let R := fun c θ : I → ℝ => (∑ i,(1-c i)*θ i)^2 +
      ∑ i,(c i)^2/e i*(s i+(1-e i)*(θ i)^2)
    let v := fun i => (s i+(1-e i)*(B i)^2)/e i
    let C := fun (t : ℝ) i => min 1 (t*B i/v i)
    (∀ c,ok c → IsGreatest {z | ∃ θ,(∀ i,|θ i|≤B i) ∧ R c θ=z} (R c B)) ∧
      ∃ t ∈ Set.Icc (0:ℝ) (∑ i,B i), t=(∑ i,(1-C t i)*B i) ∧ ok (C t) ∧
        ∀ c,ok c → (∑ i,v i*(c i-C t i)^2) ≤ R c B-R (C t) B ∧
          (R c B=R (C t) B ↔ c=C t) := by
  intro ok R v C
  have vp i : 0<v i := div_pos (add_pos_of_pos_of_nonneg (hs i)
    (mul_nonneg (sub_nonneg.mpr (he i).2) (sq_nonneg _))) (he i).1
  constructor
  · intro c hc; refine ⟨⟨B,fun i => (abs_of_nonneg (hB i)).le,rfl⟩,?_⟩; rintro _ ⟨θ,h,rfl⟩
    have bias : |∑ i,(1-c i)*θ i| ≤ ∑ i,(1-c i)*B i := by
      apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hc i).2)]
      exact mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr (hc i).2)
    apply add_le_add
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bias 2
    · apply sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (he i).1.le)
      apply add_le_add_right; apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (he i).2)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  · let M := ∑ i,B i; have mn : 0≤M := sum_nonneg fun i _ => hB i
    let A := fun c : I → ℝ => ∑ i,(1-c i)*B i
    let F := fun t : ℝ => t-A (C t)
    have sat t (hn : 0≤t) : ok (C t) := fun i => ⟨le_min zero_le_one
      (div_nonneg (mul_nonneg hn (hB i)) (vp i).le),min_le_left _ _⟩
    have start : F 0≤0 := by
      simp only [F,A,C,zero_sub,zero_mul,zero_div,zero_le_one,inf_of_le_right,sub_zero,one_mul,
        Left.neg_nonpos_iff]; exact mn
    have last : 0≤F M := by
      apply sub_nonneg.mpr; apply sum_le_sum; intro i _
      exact mul_le_of_le_one_left (hB i) (by linarith only [(sat M mn i).1])
    obtain ⟨t,ht,root⟩ := intermediate_value_Icc mn
      (show ContinuousOn F (Set.Icc 0 M) by dsimp [F,A,C]; fun_prop) ⟨start,last⟩
    have balance : t=A (C t) := sub_eq_zero.mp root
    refine ⟨t,ht,balance,sat t ht.1,?_⟩; intro c hc
    let u := C t
    have grad i : 0 ≤ (v i*u i-t*B i)*(c i-u i) := by
      by_cases high : 1 ≤ t*B i/v i
      · have eu : u i=1 := min_eq_left high; rw [eu]; apply mul_nonneg_of_nonpos_of_nonpos
        · linarith only [(one_le_div (vp i)).mp high]
        · linarith only [(hc i).2]
      · have eu : u i=t*B i/v i := min_eq_right (le_of_not_ge high); rw [eu]
        have zero : v i*(t*B i/v i)-t*B i=0 := by field_simp [(vp i).ne']; ring
        rw [zero,zero_mul]
    have formula c : R c B=(A c)^2+∑ i,v i*(c i)^2 := by
      dsimp only [R,A]; congr 1; exact sum_congr rfl fun i _ => by dsimp [v]; ring
    have delta : A c-t = -(∑ i,B i*(c i-u i)) := by
      rw [balance]; change A c-A u=_; dsimp only [A]; rw [←sum_sub_distrib,←sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    have id i : v i*(c i)^2-v i*(u i)^2 = v i*(c i-u i)^2+
        2*((v i*u i-t*B i)*(c i-u i))+(2*t)*(B i*(c i-u i)) := by ring
    have eq := sum_congr (rfl : (univ:Finset I)=univ) (fun i _ => id i)
    simp_rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at eq
    have G := sum_nonneg (s:=univ) fun i _ => grad i
    have bound : (∑ i,v i*(c i-u i)^2) ≤ R c B-R u B := by
      rw [formula,formula,←balance]
      nlinarith only [eq,G,sq_nonneg (A c-t),congrArg (fun x : ℝ => 2*t*x) delta]
    refine ⟨bound,⟨?_,fun h => h ▸ rfl⟩⟩; intro same
    have nn i : 0≤v i*(c i-u i)^2 := mul_nonneg (vp i).le (sq_nonneg _)
    change R c B=R u B at same
    have zero := le_antisymm (by simpa [same] using bound : (∑ i,v i*(c i-u i)^2)≤0)
      (sum_nonneg fun i _ => nn i)
    funext i; have localEq := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp localEq).resolve_left (vp i).ne'))

end InformationTheory
