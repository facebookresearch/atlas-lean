/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A third position lag distinguishes the orientation of the two edge flows on a path.**
A stationary reversible walk on three ordered sites has known positive masses with
reciprocals $a,c,b$ from left to right. Its two edge flows total $S>0$; write $t$ for the
left flow divided by $S$. For the position observable $(-1,0,1)$ the first difference of
its covariance sequence gives $S$. The next two alternating differences at lag zero,
divided by $S^2,S^3$ respectively, are $F(t),G(t)$ below. Joint equality for two candidates
forces the same flow split unless the outer site masses agree, in which case exchanging the
edges is the only other fit. The two lower differences alone can give two physical splits
even with different outer masses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.31, p. 181, poses a problem for a stationary transition law.
Proved here: the position-covariance distinction between two candidate path flows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_lag_path_flow_polarity (a b c t u : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) :
    let F := fun t : ℝ => a*t^2+c*(2*t-1)^2+b*(1-t)^2
    let G := fun t : ℝ => t*(a*t+c*(2*t-1))^2+(1-t)*(b*(1-t)-c*(2*t-1))^2
    (F t=F u ∧ G t=G u) ↔ t=u ∨ (a=b ∧ t+u=1) := by
  intro F G; let A := a+2*c; let B := b+2*c; let K := A+B; let m := B/K
  let z := A*m-c
  have kp : 0<K := by dsimp only [K,A,B]; positivity
  have mk : m*K=B := div_mul_cancel₀ _ kp.ne'
  have bal : B*(1-m)-c=z := by dsimp only [z,K] at *; linarith only [mk]
  have quad x : F (m+x)=F m+K*x^2 := by
    dsimp only [F,K,A,B] at mk ⊢; linear_combination 2*x*mk
  have cubic x : G (m+x)=z^2+(2*z*K+A*B)*x^2+K*(A-B)*x^3 := by
    change (m+x)*(a*(m+x)+c*(2*(m+x)-1))^2+_= _
    have first : a*(m+x)+c*(2*(m+x)-1)=z+A*x := by dsimp only [z,A]; ring
    have last : b*(1-(m+x))-c*(2*(m+x)-1)=z-B*x := by
      dsimp only [B] at bal ⊢; linear_combination bal
    rw [first,last]; dsimp only [K] at mk ⊢
    linear_combination (2*z*x+(A-B)*x^2)*mk
  constructor
  · rintro ⟨q,g⟩; let x := t-m; let y := u-m
    have tx : t=m+x := by dsimp only [x]; ring
    have uy : u=m+y := by dsimp only [y]; ring
    rw [tx,uy,quad,quad] at q; rw [tx,uy,cubic,cubic] at g
    have eq : x^2=y^2 := by apply mul_left_cancel₀ kp.ne'; linarith only [q]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · left; linarith only [tx,uy,h]
    · by_cases zero : y=0
      · left; linarith only [tx,uy,h,zero]
      · right; rw [h] at g
        have ab : (A-B)*(K*y^3)=0 := by linear_combination -g/2
        have j := sub_eq_zero.mp ((mul_eq_zero.mp ab).resolve_right
          (mul_ne_zero kp.ne' (pow_ne_zero 3 zero)))
        have half : (2*m-1)*K=0 := by dsimp only [K] at mk ⊢; linear_combination 2*mk-j
        have hm := (mul_eq_zero.mp half).resolve_right kp.ne'
        exact ⟨by dsimp only [A,B] at j; linarith only [j],by linarith only [h,tx,uy,hm]⟩
  · rintro (rfl|⟨rfl,e⟩)
    · exact ⟨rfl,rfl⟩
    · have h : u=1-t := by linarith only [e]
      rw [h]; dsimp only [F,G]; constructor <;> ring

end InformationTheory
