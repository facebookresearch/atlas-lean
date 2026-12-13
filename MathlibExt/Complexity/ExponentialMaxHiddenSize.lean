/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **The skew of an exponential batch maximum identifies its unrecorded size.**
For a maximum of iid exponential waits of scale $b>0$, the ordered spacings contribute
means $b/j$, variances $b^2/j^2$ and third cumulants $2b^3/j^3$. A common additive
shift changes only the mean. Among batches of at least two draws, no two different
sizes, scales or shifts produce the same first three readings. Size identification
uses the strict decrease of squared standardized skew across consecutive sizes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes independent uniform draws and random
ordering. The inverse for shifted exponential maxima is proved here. -/
theorem exponential_max_hidden_size (n m : ℕ) (b c t u : ℝ) (pb : 0 < b) (pc : 0 < c) :
    let H := fun (k j : ℕ) => ∑ i∈range k,(1/((i:ℝ)+1))^j
    let Q := fun k : ℕ => (H (k+2) 3)^2/(H (k+2) 2)^3
    let obs := fun (k : ℕ) (b t : ℝ) => (t+b*H (k+2) 1,b^2*H (k+2) 2,2*b^3*H (k+2) 3)
    StrictAnti Q ∧ (obs n b t=obs m c u ↔ n=m ∧ b=c ∧ t=u) := by
  intro H Q obs
  have pos k j : 0<H (k+2) j := by
    apply sum_pos'; exacts [fun i _ => (by positivity),⟨0,by simp,by positivity⟩]
  have succ k j : H (k+1) j=H k j+(1/((k:ℝ)+1))^j := sum_range_succ _ _
  have dec : StrictAnti Q := by
    apply strictAnti_nat_of_succ_lt; intro k
    let a := 1/((k+2:ℕ)+1:ℝ); let B := H (k+2) 2; let C := H (k+2) 3
    have pa : 0<a := by dsimp only [a]; positivity
    have pB : 0<B := pos _ _; have pC : 0<C := pos _ _
    have compare : a*B≤C := by
      dsimp only [B,C,H]; rw [mul_sum]; apply sum_le_sum; intro i hi
      have le : (i:ℝ)+1≤(k+2:ℕ)+1 := by
        exact_mod_cast (show i+1≤k+2+1 by have := mem_range.mp hi; omega)
      have h : a≤1/((i:ℝ)+1) := one_div_le_one_div_of_le (by positivity) le
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1/((i:ℝ)+1)))]
    change (H ((k+2)+1) 3)^2/(H ((k+2)+1) 2)^3<C^2/B^3
    rw [succ (k+2) 3,succ (k+2) 2]; change (C+a^3)^2/(B+a^2)^3<C^2/B^3
    have ratio : (C+a^3)*B≤C*(B+a^2) := by
      nlinarith only [mul_le_mul_of_nonneg_right compare (sq_nonneg a)]
    have sq := pow_le_pow_left₀ (show 0≤(C+a^3)*B by positivity) ratio 2
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    calc (C+a^3)^2*B^3 ≤ (C*(B+a^2))^2*B := by nlinarith only [mul_le_mul_of_nonneg_right sq pB.le]
         _ < C^2*(B+a^2)^3 := by
           have h := sq_pos_of_pos (mul_pos pC (by positivity : 0<B+a^2))
           nlinarith only [mul_pos h (sq_pos_of_pos pa)]
  refine ⟨dec,?_⟩; constructor
  · intro h; obtain ⟨l,v,z⟩ := (show _ ∧ _ ∧ _ by simpa only [obs,Prod.mk.injEq] using h)
    have shape (k : ℕ) (x : ℝ) (px : 0<x) : (2*x^3*H (k+2) 3)^2/(4*(x^2*H (k+2) 2)^3)=Q k := by
      dsimp only [Q]; have p := pos k 2; field_simp; ring
    have same := dec.injective (show Q n=Q m by rw [←shape n b pb,←shape m c pc,v,z])
    subst m; have bc := (sq_eq_sq₀ pb.le pc.le).mp (mul_right_cancel₀ (pos n 2).ne' v)
    subst c; exact ⟨rfl,rfl,by linarith only [l]⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
