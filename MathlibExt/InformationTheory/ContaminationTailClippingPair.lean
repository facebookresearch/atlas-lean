/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Two clipping levels construct a least-favorable likelihood ratio from contamination floors.**
On a finite alphabet let $a_i,b_i>0$ be the retained masses of two laws. Both totals are below
one, but the sum of their pointwise maxima exceeds one. Each adversary may distribute its
missing mass arbitrarily. There are $l,h\in(0,1)$ for which $P_i=\max(a_i,lb_i)$ and
$Q_i=\max(b_i,ha_i)$ are normalized. On every strict upper tail of the same statistic $Q_i/P_i$,
$P$ has at least as much mass as any admissible first law, and $Q$ at most as much as any
admissible second law. Thresholds at atoms are included; no random tie convention is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.31, p. 338, assumes two likelihood-tail orders for robust testing.
Proved here: construction of both tail orders from nonoverlapping finite contamination classes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem contamination_tail_clipping_pair {I : Type*} [Fintype I] (a b : I → ℝ)
    (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) (asum : ∑ i, a i < 1) (bsum : ∑ i, b i < 1)
    (cross : 1 < ∑ i, max (a i) (b i)) :
    ∃ l∈Ioo (0:ℝ) 1,∃ h∈Ioo (0:ℝ) 1,
      let P := fun i => max (a i) (l*b i); let Q := fun i => max (b i) (h*a i)
      let tail := fun (v : I → ℝ) (t : ℝ) => ∑ i,if t<Q i/P i then v i else 0
      (∑ i,P i)=1 ∧ (∑ i,Q i)=1 ∧ ∀ v w : I → ℝ,(∀ i,a i≤v i ∧ b i≤w i) →
        (∑ i,v i)=1 → (∑ i,w i)=1 → ∀ t,tail v t≤tail P t ∧ tail Q t≤tail w t := by
  classical
  have level (u v : I → ℝ) (up : ∀ i,0<u i) (us : ∑ i,u i<1) (uv : 1<∑ i,max (u i) (v i)) :
      ∃ l∈Ioo (0:ℝ) 1,(∑ i,max (u i) (l*v i))=1 := by
    let F := fun l : ℝ => ∑ i,max (u i) (l*v i)
    have c : Continuous F := by dsimp only [F]; fun_prop
    have z : F 0<1 := by simpa [F,max_eq_left (up _).le] using us
    have o : 1<F 1 := by simpa [F] using uv
    obtain ⟨l,li,hit⟩ := intermediate_value_Icc zero_le_one c.continuousOn ⟨z.le,o.le⟩
    refine ⟨l,⟨lt_of_le_of_ne li.1 ?_,lt_of_le_of_ne li.2 ?_⟩,hit⟩
    · rintro rfl; linarith only [z,hit]
    · rintro rfl; linarith only [o,hit]
  obtain ⟨l,li,pn⟩ := level a b ap asum cross
  obtain ⟨h,hi,qn⟩ := level b a bp bsum (by simpa only [max_comm] using cross)
  refine ⟨l,li,h,hi,?_⟩; intro P Q tail; refine ⟨pn,qn,?_⟩; intro v w floors vs ws t
  have pp i : 0<P i := (ap i).trans_le (le_max_left _ _)
  have lh : h*l<1 := by nlinarith only [li.2,mul_pos (sub_pos.mpr hi.2) li.1]
  have lo i : h≤Q i/P i := by
    apply (le_div_iff₀ (pp i)).mpr; dsimp only [P]; rw [mul_max_of_nonneg _ _ hi.1.le]
    apply max_le (le_max_right _ _) ((show h*(l*b i)≤b i by
      nlinarith only [mul_le_mul_of_nonneg_right lh.le (bp i).le]).trans (le_max_left _ _))
  have upper i : Q i/P i≤1/l := by
    rw [div_le_div_iff₀ (pp i) li.1,one_mul]; dsimp only [Q]; rw [max_mul_of_nonneg _ _ li.1.le]
    apply max_le (by simpa only [mul_comm] using (le_max_right (a i) (l*b i)))
      ((show h*a i*l≤a i by nlinarith only [mul_le_mul_of_nonneg_right lh.le (ap i).le]).trans
        (le_max_left _ _))
  constructor
  · by_cases high : 1/l≤t
    · have empty i := not_lt_of_ge ((upper i).trans high); simp [tail,empty]
    · push Not at high
      let rest := fun (d : I → ℝ) => ∑ i,if t<Q i/P i then 0 else d i
      have split (d : I → ℝ) : tail d t+rest d=∑ i,d i := by
        dsimp only [tail,rest]; rw [←sum_add_distrib]; apply sum_congr rfl
        intro i _; split_ifs <;> simp
      have r : rest P≤rest v := by
        apply sum_le_sum; intro i _; split_ifs with j
        · exact le_rfl
        · apply le_trans _ (floors i).1; apply max_le le_rfl; by_contra! e
          have qq : Q i=b i := max_eq_left (by
            have a₁ := mul_lt_mul_of_pos_left e hi.1
            have a₂ := mul_lt_mul_of_pos_right lh (bp i); nlinarith only [a₁,a₂])
          have eq : Q i/P i=1/l := by
            rw [qq,show P i=l*b i from max_eq_right e.le]; field_simp [(bp i).ne',li.1.ne']
          exact j (eq ▸ high)
      have u := split P; have k := split v; change (∑ i,P i)=1 at pn
      linarith only [u,k,pn,vs,r]
  · by_cases small : t<h
    · have full i := small.trans_le (lo i); simpa only [tail,full,ite_true,ws] using qn.le
    · apply sum_le_sum; intro i _; split_ifs with j
      · apply le_trans _ (floors i).2; apply max_le le_rfl; by_contra! e
        have pp' : P i=a i := max_eq_left (by
          have a₁ := mul_lt_mul_of_pos_left e li.1
          have a₂ := mul_lt_mul_of_pos_right lh (ap i); nlinarith only [a₁,a₂])
        have eq : Q i/P i=h := by
          rw [pp',show Q i=h*a i from max_eq_right e.le]; field_simp [(ap i).ne']
        exact small (eq ▸ j)
      · exact le_rfl

end InformationTheory
