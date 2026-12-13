/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Optimal averaging with one adverse sample substitution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates the mean of an oracle by averaging.
The heterogeneous single-substitution design and its exact equality statement are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.StandbySampleWeightThreshold
open Finset

/-- **Variance when one named oracle estimate is replaced by a noisier standby.**
Finitely many baseline estimates are independent and unbiased, with variance $v_i$. Substitution
at $j$ adds variance $s_j^2$ there, preserving independence and expectation. Coefficients $w$
are selected before the adversely chosen substitution is known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an accurate oracle average. The
single-substitution risk for a weighted unbiased estimate is defined here. -/
def risk {I : Type*} [Fintype I] (v s w : I → ℝ) (j : I) :=
  (∑ i,v i*(w i)^2)+(s j*w j)^2

/-- **A threshold law on substitutions certifies the unique minimax averaging weights.**
Write $s_i>0$ for the square root of the variance surcharge. Choose $h$ so the
positive parts of $(h s_i-v_i)/s_i^2$ sum to one. These are least-favorable
substitution probabilities. The optimal weights are proportional to the reciprocals
of $\max(v_i,h s_i)$ and the value is their reciprocal normalizer. Every site
with positive least-favorable mass attains the worst risk. No other unit-sum
weight vector, even one with negative coordinates, meets the same bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan analyzes estimation of a finite mean. This
design and saddle certificate are for an adversarial variance increase at one unknown sample. -/
theorem design {I : Type*} [Fintype I] (o : I) (v s : I → ℝ)
    (pos : ∀ i, 0 < v i ∧ 0 < s i) :
    ∃ h>0,let p := fun i ↦ max 0 ((h*s i-v i)/(s i)^2)
      let d := fun i ↦ v i+p i*(s i)^2; let C := 1/(∑ i,1/d i); let x := fun i ↦ C/d i
      (∑ i,p i)=1 ∧ (∑ i,x i)=1 ∧ (∀ j,risk v s x j≤C ∧ (0<p j → risk v s x j=C)) ∧
        ∀ w : I → ℝ,(∑ i,w i)=1 →
          ((∑ j,p j*risk v s w j)=C+∑ i,d i*(w i-x i)^2) ∧ ((∀ j,risk v s w j≤C) ↔ w=x) := by
  classical
  let P := fun (h : ℝ) i ↦ max 0 ((h*s i-v i)/(s i)^2)
  let mass := fun h ↦ ∑ i,P h i; let H := (v o+(s o)^2)/s o
  have sq i := sq_pos_of_pos (pos i).2
  have h0 : mass 0=0 := by
    simp [mass,P,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos _).1.le) (sq _).le]
  have Hpos : 0<H := div_pos (add_pos (pos o).1 (sq o)) (pos o).2
  have Ho : P H o=1 := by
    dsimp only [P,H]; rw [div_mul_cancel₀ _ (pos o).2.ne']
    simp [div_self (sq o).ne']
  have hH : 1≤mass H :=
    Ho ▸ single_le_sum (fun i _ ↦ le_max_left 0 ((H*s i-v i)/(s i)^2)) (mem_univ o)
  have cont : Continuous mass := by dsimp [mass,P]; fun_prop
  obtain ⟨h,range,prob⟩ := intermediate_value_Icc Hpos.le cont.continuousOn
    (show 1∈Set.Icc (mass 0) (mass H) by rw [h0]; exact ⟨zero_le_one,hH⟩)
  have ph : 0<h := lt_of_le_of_ne range.1 (fun eq ↦ by rw [←eq,h0] at prob; norm_num at prob)
  refine ⟨h,ph,?_⟩; intro p d C x
  have nn i : 0≤p i := le_max_left ..
  have pd i : 0<d i := add_pos_of_pos_of_nonneg (pos i).1 (mul_nonneg (nn i) (sq i).le)
  have Z : 0<∑ i,1/d i := lt_of_lt_of_le (one_div_pos.mpr (pd o))
    (single_le_sum (fun i _ ↦ (one_div_pos.mpr (pd i)).le) (mem_univ o))
  have pc : 0<C := one_div_pos.mpr Z
  have den i : h*s i≤d i := by
    have z := (div_le_iff₀ (sq i)).mp (le_max_right 0 ((h*s i-v i)/(s i)^2))
    dsimp only [d,p]; linarith only [z]
  have tight i (live : 0<p i) : d i=h*s i := by
    have z : 0<(h*s i-v i)/(s i)^2 := (lt_max_iff.mp live).resolve_left (lt_irrefl _)
    dsimp only [d,p]; rw [max_eq_right z.le,div_mul_cancel₀ _ (sq i).ne']; ring
  have normal : (∑ i,x i)=1 := by
    calc _ = C*(∑ i,1/d i) := by rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp only [x]; ring
         _ = 1 := one_div_mul_cancel Z.ne'
  have dx i : d i*x i=C := mul_div_cancel₀ _ (pd i).ne'
  have sqBound i : (s i*x i)^2≤(C/h)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (pos i).2.le (div_pos pc (pd i)).le) _ 2
    change s i*(C/d i)≤C/h; rw [←mul_div_assoc,div_le_div_iff₀ (pd i) ph]
    nlinarith only [mul_nonneg pc.le (sub_nonneg.mpr (den i))]
  have active i (pg : 0<p i) : s i*x i=C/h := by
    dsimp only [x]; rw [tight i pg]; field_simp [ph.ne',(pos i).2.ne']
  have mean (w : I → ℝ) : (∑ j,p j*risk v s w j)=∑ i,d i*(w i)^2 := by
    dsimp only [risk,d]
    simp only [mul_add,sum_add_distrib,←sum_mul,show (∑ j,p j)=1 from prob,one_mul]
    rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  have atx : (∑ i,d i*(x i)^2)=C := by
    calc _ = ∑ i,C*x i := sum_congr rfl (fun i _ ↦ by linear_combination (x i)*(dx i))
         _ = C := by rw [←mul_sum,normal,mul_one]
  have flat : (∑ j,p j*risk v s x j)=(∑ i,v i*(x i)^2)+(C/h)^2 := by
    have term j : p j*(s j*x j)^2=p j*(C/h)^2 := by
      by_cases eq : p j=0
      · rw [eq,zero_mul,zero_mul]
      · rw [active j (lt_of_le_of_ne (nn j) (Ne.symm eq))]
    dsimp only [risk]
    simp only [mul_add,term,sum_add_distrib,←sum_mul,show (∑ j,p j)=1 from prob,one_mul]
  rw [mean,atx] at flat
  have opt j : risk v s x j≤C := by dsimp only [risk]; rw [flat]; linarith only [sqBound j]
  refine ⟨prob,normal,fun j ↦ ⟨opt j,?_⟩,?_⟩
  · intro live; dsimp only [risk]; rw [active j live]; exact flat.symm
  intro w total; have identity : (∑ i,d i*(w i)^2)=C+∑ i,d i*(w i-x i)^2 := by
    have each i : d i*(w i)^2=d i*(x i)^2+2*C*(w i-x i)+d i*(w i-x i)^2 := by
      linear_combination 2*(w i-x i)*(dx i)
    rw [sum_congr rfl (fun i _ ↦ each i),sum_add_distrib,sum_add_distrib,atx,
      ←mul_sum,sum_sub_distrib,total,normal]; ring
  refine ⟨(mean w).trans identity,?_⟩; constructor
  · intro bound
    have le := sum_le_sum (s:=(univ : Finset I))
      (fun i _ ↦ mul_le_mul_of_nonneg_left (bound i) (nn i))
    rw [mean,identity,←sum_mul,show (∑ i,p i)=1 from prob,one_mul] at le
    have nn' i (_ : i∈(univ : Finset I)) := mul_nonneg (pd i).le (sq_nonneg (w i-x i))
    have h := (sum_eq_zero_iff_of_nonneg nn').mp
      (le_antisymm (by linarith only [le]) (sum_nonneg nn'))
    exact funext fun i ↦ sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp
      ((mul_eq_zero.mp (h i (mem_univ _))).resolve_left (pd i).ne'))
  · rintro rfl j; exact opt j

end MathlibExt.Probability.StandbySampleWeightThreshold
