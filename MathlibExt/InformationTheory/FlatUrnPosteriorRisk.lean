/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Mean and squared risk for an explicit weight family on a remaining count.**
For natural numbers $s$, $f$ and $r$, give each $j\in\{0,\dots,r\}$ the weight
$w_j=\binom{s+j}{j}\binom{f+r-j}{r-j}$, and write $E$ for the average with weights $w_j/Z$,
where $Z=\sum_j w_j>0$. Write $A=s+1$, $B=f+1$ and $T=A+B$. The mean of $j$ under $E$ is
$m=rA/T$. With $V=rAB(T+r)/(T^2(T+1))$, every $d$ has $E[(j-d)^2]=V+(d-m)^2$, so $V$ is the
least value of $E[(j-d)^2]$.

Source: K. P. Murphy, *Probabilistic Machine Learning: An Introduction*, MIT Press, 2022,
author's online version of 18 April 2025, §4.6.2, the beta-binomial model, with $N_1=s$
successes and $N_0=f$ failures: the posterior is in §4.6.2.4, eqs. (4.112)–(4.114), p. 131
(the binomial likelihood in §4.6.2.9, p. 134), its mean in §4.6.2.7, eqs. (4.123)–(4.124),
p. 133, and its variance in §4.6.2.8, eq. (4.126), p. 133. Proved here: these identities for
the explicit weights $w_j$ and the decomposition of the squared risk. -/
public theorem flat_urn_posterior_risk (s f r : ℕ) :
    let w := fun j : ℕ => (((s+j).choose j:ℝ)*((f+(r-j)).choose (r-j):ℝ))
    let Z := ∑ j ∈ range (r+1),w j
    let E := fun g : ℕ → ℝ => (∑ j ∈ range (r+1),w j*g j)/Z
    let A : ℝ := s+1; let B : ℝ := f+1; let T := A+B
    let m := (r:ℝ)*A/T; let V := r*A*B*(T+r)/(T^2*(T+1))
    0<Z ∧ E (fun j => j)=m ∧ (∀ d : ℝ,E (fun j => ((j:ℝ)-d)^2)=V+(d-m)^2) ∧
      IsLeast {v | ∃ d : ℝ,E (fun j => ((j:ℝ)-d)^2)=v} V := by
  intro w Z E A B T m V
  have wp (j : ℕ) : 0 < w j := by
    dsimp only [w]; exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega : j≤s+j))
      (Nat.choose_pos (by omega : r-j≤f+(r-j)))
  have zp : 0<Z := sum_pos (fun j _ => wp j) ⟨0,mem_range.mpr (by omega)⟩
  have tp : 0<T := by dsimp only [T,A,B]; positivity
  let up := fun j : ℕ => (A+j)*((r:ℝ)-j)
  let down := fun j : ℕ => (j:ℝ)*(B+r-j)
  have flow (j : ℕ) (hj : j<r) : w j*up j=w (j+1)*down (j+1) := by
    let k := r-(j+1); have e : r-j=k+1 := by dsimp [k]; omega
    have a := Nat.add_one_mul_choose_eq (s+j) j; have b := Nat.add_one_mul_choose_eq (f+k) k
    have z : ((s+j+1)*(s+j).choose j)*((f+(k+1)).choose (k+1)*(k+1)) =
        ((s+j+1).choose (j+1)*(j+1))*((f+k+1)*(f+k).choose k) := by rw [a,←Nat.add_assoc f k 1,←b]
    dsimp only [w,up,down,A,B]; rw [e]; change _ = (((s+(j+1)).choose (j+1):ℝ)*(f+k).choose k)*_
    have zr := congrArg (fun a : ℕ => (a:ℝ)) z; push_cast at zr ⊢
    have rk : (r:ℝ)=(j:ℝ)+k+1 := by exact_mod_cast (show r=j+k+1 by omega)
    rw [rk]; simp only [←Nat.add_assoc] at zr ⊢; linarith only [zr]
  have swap (g : ℝ → ℝ) : (∑ j ∈ range (r+1),w j*up j*g (j+1))=
      ∑ j ∈ range (r+1),w j*down j*g j := by
    rw [sum_range_succ,sum_range_succ' (f:=fun j : ℕ => w j*down j*g j)]
    simp only [up,sub_self,mul_zero,zero_mul,add_zero,down,Nat.cast_zero] at *
    apply sum_congr rfl; intro j hj; rw [flow j (mem_range.mp hj)]; push_cast; rfl
  let S₁ := ∑ j ∈ range (r+1),w j*(j:ℝ)
  let S₂ := ∑ j ∈ range (r+1),w j*(j:ℝ)^2
  have moments (u v a b c : ℝ) (pt : ∀ j : ℕ, up j*(u*(j+1)+v)-down j*(u*j+v)=a*j^2+b*j+c) :
      a*S₂+b*S₁+c*Z=0 := by
    have h := swap (fun x => u*x+v)
    calc
      a*S₂+b*S₁+c*Z = ∑ j ∈ range (r+1), w j*(a*j^2+b*j+c) := by
        dsimp only [S₁,S₂,Z]; rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ = (∑ j ∈ range (r+1),w j*up j*(u*((j:ℝ)+1)+v))-
          (∑ j ∈ range (r+1),w j*down j*(u*j+v)) := by
        rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _; rw [←pt]; ring
      _ = 0 := sub_eq_zero.mpr h
  have first := moments 0 1 0 (-T) (A*r) (by intro j; dsimp only [up,down,T]; ring)
  have second := moments 1 (-1) (-(T+1)) (A*r+B+r) 0 (by intro j; dsimp only [up,down,T]; ring)
  have h₁ : S₁=m*Z := by dsimp only [m]; field_simp [tp.ne']; linarith only [first]
  have h₂ : S₂=(V+m^2)*Z := by
    dsimp only [V,m]; field_simp [tp.ne',(show T+1≠0 by positivity)]
    dsimp only [T] at first second ⊢; linear_combination -(A+B)^2*second-(A+B)*(A*r+B+r)*first
  have risk d : E (fun j => ((j:ℝ)-d)^2)=V+(d-m)^2 := by
    have pt (j : ℕ) : w j*((j:ℝ)-d)^2=w j*(j:ℝ)^2-(2*d)*(w j*j)+d^2*w j := by ring
    dsimp only [E]; simp_rw [pt]; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum]
    change (S₂-2*d*S₁+d^2*Z)/Z=_; rw [h₁,h₂]; field_simp [zp.ne']; ring
  refine ⟨zp,(div_eq_iff zp.ne').mpr h₁,risk,⟨⟨m,by rw [risk]; simp⟩,?_⟩⟩
  rintro _ ⟨d,rfl⟩; rw [risk]; exact le_add_of_nonneg_right (sq_nonneg _)

end InformationTheory
