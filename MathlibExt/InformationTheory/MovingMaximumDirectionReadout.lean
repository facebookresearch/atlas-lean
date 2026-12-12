/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Three neighboring-extreme readings identify the direction of a two-tap moving maximum.**
For independent unit Fréchet shocks take each output to be the larger of the current shock
scaled by $1-a$ and the preceding one scaled by $a$, with $0<a<1$. At reciprocal cutoffs
$p,q$ the negative log joint CDF of neighboring outputs has three contributions, one from
each shock. Its diagonal value at one determines the unordered weights only. Comparing the
two readings at $(k,1)$ and $(1,k)$, for any $k>1$, determines their order. The magnitude
of the difference is the lesser of the absolute weight gap and $(k-1)$ times the smaller
weight; the two readings agree only for equal weights.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.19, p. 178 (order statistics of independent samples).
Proved here: the directional cross-cut profile and recovery of the ordered moving weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem moving_maximum_direction_readout (k : ℝ) (kp : 1 < k) :
    let E := fun (a p q : ℝ) => a*p+max ((1-a)*p) (a*q)+(1-a)*q
    let D := fun a : ℝ => E a k 1-E a 1 k
    (∀ a p q : ℝ,exp (-(a*p))*min (exp (-((1-a)*p))) (exp (-(a*q)))*exp (-((1-a)*q))=
      exp (-E a p q)) ∧
    (∀ a∈Ioo (0:ℝ) 1,E a 1 1=1+max a (1-a) ∧
      |D a|=min |2*a-1| ((k-1)*min a (1-a)) ∧
      (0<D a ↔ a<1/2) ∧ (D a=0 ↔ a=1/2)) ∧
    ∀ a∈Ioo (0:ℝ) 1,∀ b∈Ioo (0:ℝ) 1,(E a 1 1=E b 1 1 ∧ D a=D b) ↔ a=b := by
  intro E D
  have cap (a : ℝ) : E a 1 1=1+max a (1-a) := by dsimp [E]; rw [max_comm]; ring
  have flip a : D (1-a)= -D a := by
    dsimp only [D,E]; rw [show 1-(1-a)=a by ring ]; simp only [mul_one]
    rw [max_comm (a*k) (1-a),max_comm a ((1-a)*k)]; ring
  have low a (ha : a∈Ioo (0:ℝ) 1) (order : a≤1/2) :
      D a=min (1-2*a) ((k-1)*a) := by
    have le : a≤(1-a)*k := by nlinarith only [mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr kp),order]
    dsimp only [D,E]; simp only [mul_one,max_eq_left le]; by_cases e : a*k≤1-a
    · rw [max_eq_left e,min_eq_right (by linarith only [e])]; ring
    · rw [max_eq_right (le_of_not_ge e),min_eq_left (by linarith only [lt_of_not_ge e])]; ring
  have law a (ha : a∈Ioo (0:ℝ) 1) : |D a|=min |2*a-1| ((k-1)*min a (1-a)) ∧
      (0<D a ↔ a<1/2) ∧ (D a=0 ↔ a=1/2) := by
    rcases lt_trichotomy a (1/2) with l|e|r
    · have dz := low a ha l.le
      have pos : 0<D a := dz ▸ lt_min (by linarith only [l]) (mul_pos (sub_pos.mpr kp) ha.1)
      rw [abs_of_pos pos,dz,abs_of_neg (by linarith only [l] : 2*a-1<0),
        min_eq_left (by linarith only [l] : a≤1-a)]
      simp only [neg_sub]
      refine ⟨True.intro,iff_of_true (dz ▸ pos) l,iff_of_false (dz ▸ pos.ne') l.ne⟩
    · subst a; have z : D (1/2)=0 := by
        rw [low (1/2) ha le_rfl]; norm_num; linarith only [kp]
      rw [z]; norm_num; linarith only [kp]
    · have h' : 1-a∈Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ha.2,by linarith only [ha.1]⟩
      have lt : 1-a<1/2 := by linarith only [r]
      have dz := low (1-a) h' lt.le; rw [flip] at dz
      have neg : D a<0 := by
        have z := lt_min (by linarith only [lt] : 0<1-2*(1-a)) (mul_pos (sub_pos.mpr kp) h'.1)
        linarith only [dz,z]
      refine ⟨?_,iff_of_false neg.not_gt r.not_gt,iff_of_false neg.ne r.ne'⟩
      rw [abs_of_neg neg,dz,abs_of_pos (by linarith only [r] : 0<2*a-1),
        min_eq_right (by linarith only [r] : 1-a≤a)]
      rw [show 1-2*(1-a)=2*a-1 by ring]
  refine ⟨?_,fun a h => ⟨cap a,law a h⟩,?_⟩
  · intro a p q; dsimp only [E]; by_cases h : (1-a)*p≤a*q
    · rw [max_eq_right h,min_eq_right (exp_le_exp.mpr (neg_le_neg h)),←exp_add,←exp_add]
      congr 1; ring
    · rw [max_eq_left (le_of_not_ge h),min_eq_left (exp_le_exp.mpr (neg_le_neg (le_of_not_ge h))),
        ←exp_add,←exp_add]
      congr 1; ring
  · intro a ha b hb; constructor
    · rintro ⟨h,d⟩; rw [cap,cap] at h
      have same := (law a ha).2.1.symm.trans (d ▸ (law b hb).2.1)
      by_cases l : a<1/2
      · have r := same.mp l
        rw [max_eq_right (by linarith only [l]),max_eq_right (by linarith only [r])] at h
        linarith only [h]
      · have r : ¬b<1/2 := fun z => l (same.mpr z)
        rw [max_eq_left (by linarith only [l]),max_eq_left (by linarith only [r])] at h
        linarith only [h]
    · rintro rfl; exact ⟨rfl,rfl⟩

end InformationTheory
