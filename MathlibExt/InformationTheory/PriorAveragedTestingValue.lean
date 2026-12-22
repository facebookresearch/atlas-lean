/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset MeasureTheory Set

private theorem tent_area (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (∫ t in (0:ℝ)..1,min ((1-t)*a) (t*b))=a*b/(2*(a+b)) := by
  let c := a/(a+b)
  have cp : 0≤c := div_nonneg ha hab.le
  have cq : c≤1 := (div_le_one hab).mpr (by linarith)
  have left : (∫ t in 0..c,min ((1-t)*a) (t*b))=c^2/2*b := by
    rw [intervalIntegral.integral_congr (g:=fun t => t*b),intervalIntegral.integral_mul_const,
      integral_id]
    · ring
    · intro t ht; rw [uIcc_of_le cp] at ht
      exact min_eq_right (by have e := (le_div_iff₀ hab).mp ht.2; linarith only [e])
  have right : (∫ t in c..1,min ((1-t)*a) (t*b))=((1-c)-(1-c^2)/2)*a := by
    rw [intervalIntegral.integral_congr (g:=fun t => (1-t)*a),intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub,intervalIntegral.integral_const,integral_id]
    · simp
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro t ht; rw [uIcc_of_le cq] at ht
      exact min_eq_left (by have e := (div_le_iff₀ hab).mp ht.1; linarith only [e])
  have cont : Continuous (fun t : ℝ => min ((1-t)*a) (t*b)) := by fun_prop
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 c)
    (cont.intervalIntegrable c 1),left,right]; dsimp only [c]; field_simp [hab.ne']; ring

/-- **The prior-averaged value of a binary testing experiment.**
Let $V(t)$ be the reduction in zero-one Bayes error from observing a finite experiment
with class-one prior $t$ and class laws $P,Q$. Its area over uniform priors equals one
eighth of the triangular discrimination $\sum (P_i-Q_i)^2/(P_i+Q_i)$. Its maximum is
attained at the fair prior and equals one quarter of the absolute mass discrepancy.
Symbols of zero joint mass may be omitted.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.1, p. 329 (binary randomized decisions).
Proved here: the integrated Bayes benefit and its peak.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem prior_averaged_testing_value {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (pos : ∀ i, 0 < p i + q i)
    (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1) :
    let V := fun t : ℝ => min (1-t) t-∑ i,min ((1-t)*p i) (t*q i)
    (∫ t in (0:ℝ)..1,V t)=(∑ i,(p i-q i)^2/(p i+q i))/8 ∧
      V (1/2)=(∑ i,|p i-q i|)/4 ∧ IsGreatest {v | ∃ t∈Icc (0:ℝ) 1,V t=v} (V (1/2)) := by
  intro V
  have area i := tent_area (p i) (q i) (hp i) (hq i) (pos i)
  have base := tent_area 1 1 zero_le_one zero_le_one (by norm_num)
  simp only [mul_one] at base
  have piece i : p i*q i/(2*(p i+q i))=(p i+q i)/8-(p i-q i)^2/(p i+q i)/8 := by
    field_simp [(pos i).ne']; ring
  have sum (p' q' : I → ℝ) (h : ∑ i,p' i=1) t :
      t-(∑ i,min (q' i) (t*p' i))=∑ i,max 0 (t*p' i-q' i) := by
    have pt i : max 0 (t*p' i-q' i)=t*p' i-min (q' i) (t*p' i) := by
      cases le_total (q' i) (t*p' i) <;> grind
    simp_rw [pt,sum_sub_distrib,←mul_sum,h,mul_one]
  have fair : V (1/2)=(∑ i,|p i-q i|)/4 := by
    have pt i : min ((1-(1/2:ℝ))*p i) ((1/2:ℝ)*q i)=(p i+q i-|p i-q i|)/4 := by
      rcases le_total (p i) (q i) with le|le
      · rw [min_eq_left (by linarith only [le]),abs_of_nonpos (sub_nonpos.mpr le)]; ring
      · rw [min_eq_right (by linarith only [le]),abs_of_nonneg (sub_nonneg.mpr le)]; ring
    dsimp only [V]; simp_rw [pt,←sum_div,sum_sub_distrib,sum_add_distrib,pm,qm]; norm_num; ring
  refine ⟨?_,fair,⟨⟨1/2,by constructor <;> norm_num,rfl⟩,?_⟩⟩
  · dsimp only [V]; rw [intervalIntegral.integral_sub,intervalIntegral.integral_finsetSum];
    · simp_rw [area,piece,sum_sub_distrib,←sum_div,sum_add_distrib,pm,qm]; rw [base]; ring
    all_goals intros; apply Continuous.intervalIntegrable; fun_prop
  · rintro v ⟨t,ht,rfl⟩; dsimp only [V]; rcases le_total t (1/2) with low|hi
    · rw [min_eq_right (by linarith),min_eq_right (by norm_num),sum q _ qm,sum q _ qm]
      apply sum_le_sum; intro i _; apply max_le_max_left
      nlinarith only [mul_nonneg (sub_nonneg.mpr low) (pos i).le]
    · simp_rw [min_comm ((1-t)*_) (t*_),min_comm ((1-(1/2:ℝ))*_) ((1/2:ℝ)*_)]
      rw [min_eq_left (by linarith),min_eq_left (by norm_num),sum p _ pm,sum p _ pm]
      apply sum_le_sum; intro i _; apply max_le_max_left
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (pos i).le]

end InformationTheory
