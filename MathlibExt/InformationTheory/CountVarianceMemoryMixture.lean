/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Two count variances distinguish persistent batch effects from copying the last bit.**
Consider panels of Bernoulli readings with the same marginal variance $v>0$. In one mode
all distinct pairs have correlation $r$; in the other the correlation at distance $j$ is
$r^j$. The mode is shared by a panel, with equal marginal means in both modes. From the
count variances at lengths two and three, one recovers both $0<r<1$ and the probability
of the common-effect mode. The variance at length two alone sees no mode difference.
The theorem also gives the allowed interval for the length-three variance at a given
length-two reading, and the curvature of the count variance at every lag.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercises I.32, p. 181, and I.52, p. 186 (Markov and exchangeable models).
Proved here: count-variance inversion and feasibility for the two memory mechanisms.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem count_variance_memory_mixture (v : ℝ) (vp : 0 < v) (a b : ℝ) :
    let c := fun (r w : ℝ) (j : ℕ) => if j=0 then v else v*(w*r+(1-w)*r^j)
    let V := fun r w (n : ℕ) => ∑ i ∈ range n,∑ j ∈ range n,c r w (Nat.dist i j)
    let R := (a-2*v)/(2*v); let D := (b-2*a+v)/(2*v)
    let W := (D-R^2)/(R*(1-R))
    (∀ r w : ℝ,∀ n : ℕ,V r w (n+2)-2*V r w (n+1)+V r w n=2*c r w (n+1)) ∧
      (∀ r∈Ioo (0:ℝ) 1,∀ w∈Icc (0:ℝ) 1,
        V r w 2=a ∧ V r w 3=b ↔ r=R ∧ w=W) ∧
      ((∃ r∈Ioo (0:ℝ) 1,∃ w∈Icc (0:ℝ) 1,V r w 2=a ∧ V r w 3=b) ↔
        R∈Ioo (0:ℝ) 1 ∧ R^2≤D ∧ D≤R) := by
  intro c V R D W
  have diag r w n : V r w (n+1)-V r w n=v+2*∑ i ∈ range n,c r w (i+1) := by
    have border : (∑ i ∈ range n,c r w (Nat.dist i n))=∑ i ∈ range n,c r w (i+1) := by
      rw [←sum_range_reflect (f:=fun i => c r w (Nat.dist i n))]; apply sum_congr rfl
      intro i hi; congr 1; have lt := mem_range.mp hi; simp only [Nat.dist]; omega
    dsimp only [V]; rw [sum_range_succ]; simp_rw [sum_range_succ (n:=n),sum_add_distrib]
    rw [border]; simp_rw [Nat.dist_comm n]; rw [border]; simp [c]; ring
  have second r w n : V r w (n+2)-2*V r w (n+1)+V r w n=2*c r w (n+1) := by
    have h := diag r w (n+1); rw [sum_range_succ] at h; linarith only [h,diag r w n]
  have fit r (hr : r∈Ioo (0:ℝ) 1) w : V r w 2=a ∧ V r w 3=b ↔ r=R ∧ w=W := by
    have den := mul_pos hr.1 (sub_pos.mpr hr.2)
    have two : V r w 2=2*v+2*v*r := by norm_num [V,c,sum_range_succ,Nat.dist]; ring
    have three : V r w 3-2*V r w 2+v=2*v*(r^2+r*(1-r)*w) := by
      have e := second r w 1; norm_num [V,c,sum_range_succ,Nat.dist] at e ⊢; ring
    constructor
    · rintro ⟨g,h⟩; have rr : R=r := by dsimp only [R]; rw [←g,two]; field_simp; ring
      refine ⟨rr.symm,?_⟩; dsimp only [W,D]; rw [rr,←h,←g,three]
      field_simp [hr.1.ne',(sub_pos.mpr hr.2).ne']; ring
    · rintro ⟨eq,wt⟩; have ar : a=2*v+2*v*r := by
        have e := (eq_div_iff (show 2*v≠0 by positivity)).mp eq; linarith only [e]
      have rD : D=r^2+r*(1-r)*w := by
        change w=(D-R^2)/(R*(1-R)) at wt; rw [←eq] at wt
        have e := (eq_div_iff den.ne').mp wt; linarith only [e]
      have read := (div_eq_iff (show 2*v≠0 by positivity)).mp rD
      exact ⟨two.trans ar.symm,by rw [two] at three; linarith only [three,read,ar]⟩
  refine ⟨second,fun r hr w _ => fit r hr w,⟨?_,?_⟩⟩
  · rintro ⟨r,hr,w,hw,obs⟩; obtain ⟨er,ew⟩ := (fit r hr w).mp obs
    have den := mul_pos hr.1 (sub_pos.mpr hr.2); rw [er] at den
    have l : 0≤(D-R^2)/(R*(1-R)) := by change 0≤W; rw [←ew]; exact hw.1
    have u : (D-R^2)/(R*(1-R))≤1 := by change W≤1; rw [←ew]; exact hw.2
    refine ⟨er ▸ hr,by have t := (le_div_iff₀ den).mp l; linarith only [t],?_⟩
    nlinarith only [(div_le_one den).mp u]
  · rintro ⟨hr,l,u⟩; have den := mul_pos hr.1 (sub_pos.mpr hr.2)
    have unit : W≤1 := (div_le_one den).mpr (by nlinarith only [u])
    exact ⟨R,hr,W,⟨div_nonneg (sub_nonneg.mpr l) den.le,unit⟩,
      (fit R hr W).mpr ⟨rfl,rfl⟩⟩

end InformationTheory
