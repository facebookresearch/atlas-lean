/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An interval-containment meter for two independent tape visits -/

@[expose] public section
namespace SpanMeter

/-- **A nonempty interval reports the probability of containing both visits, up to floor and gain.**
At each cut of a finite tape, the two cumulative tables give the separate
probabilities of an address strictly below the cut. For cuts i before j,
the reading on the intervening cells is a common floor plus a common gain
times the two interval masses multiplied together. The visits are independent
but need not have the same law. The formula itself permits real inputs.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape cells. This calibrated span meter is local. Defined here. -/
def readout (P Q : ℕ → ℝ) (a g : ℝ) (i j : ℕ) := a+g*(P j-P i)*(Q j-Q i)

private theorem normal (a b c A B C : ℝ) :
    ∃ x y z : ℝ, (x≠0 ∨ y≠0 ∨ z≠0) ∧ a*x+b*y+c*z=0 ∧ A*x+B*y+C*z=0 := by
  by_cases h : a*B-b*A=0
  · by_cases az : a=0
    · by_cases bz : b=0
      · by_cases e : A=0
        · exact ⟨1,0,0,by norm_num,by simp [az],by simp [e]⟩
        · exact ⟨B,-A,0,Or.inr (Or.inl (neg_ne_zero.mpr e)),by simp [az,bz],by ring⟩
      · exact ⟨b,-a,0,Or.inl bz,by ring,by linarith⟩
    · exact ⟨b,-a,0,Or.inr (Or.inl (neg_ne_zero.mpr az)),by ring,by linarith⟩
  · exact ⟨b*C-c*B,c*A-a*C,a*B-b*A,Or.inr (Or.inr h),by ring,by ring⟩

private theorem expand (a b c d e f x y z : ℝ) :
    (a*x+b*y+c*z)*(d*x+e*y+f*z)=
    a*d*(x^2-x*y)+b*e*(y^2-x*y-y*z+x*z)+c*f*(z^2-y*z)+
    (a+b)*(d+e)*(x*y-x*z)+(b+c)*(e+f)*(y*z-x*z)+(a+b+c)*(d+e+f)*(x*z) := by ring

private theorem positive (x y z : ℝ) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0<x^2+y^2+z^2-x*y-y*z := by
  by_contra! h; have identity : 2*(x^2+y^2+z^2-x*y-y*z)=x^2+z^2+(x-y)^2+(y-z)^2 := by ring
  have a : x^2=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg (x-y),sq_nonneg (y-z)]
  have b : z^2=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg (x-y),sq_nonneg (y-z)]
  have c : (x-y)^2=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg (x-y),sq_nonneg (y-z)]
  have ax : x=0 := by_contra fun ne => (pow_ne_zero 2 ne) a
  have bz : z=0 := by_contra fun ne => (pow_ne_zero 2 ne) b
  have xy : x-y=0 := by_contra fun ne => (pow_ne_zero 2 ne) c
  rcases nz with hn|hn|hn
  · exact hn ax
  · exact hn (by linarith)
  · exact hn bz

private theorem floorEq (p q r s u v P Q R S U V a g b h : ℝ)
    (one : a + g * p * s = b + h * P * S)
    (two : a + g * q * u = b + h * Q * U)
    (three : a + g * r * v = b + h * R * V)
    (first : a + g * (p + q) * (s + u) = b + h * (P + Q) * (S + U))
    (last : a + g * (q + r) * (u + v) = b + h * (Q + R) * (U + V))
    (all : a + g * (p + q + r) * (s + u + v) = b + h * (P + Q + R) * (S + U + V)) : a = b := by
  obtain ⟨x,y,z,nz,lhs,rhs⟩:=normal p q r P Q R
  have eq : (a-b)*(x^2+y^2+z^2-x*y-y*z)+g*((p*x+q*y+r*z)*(s*x+u*y+v*z))-
      h*((P*x+Q*y+R*z)*(S*x+U*y+V*z))=0 := by
    rw [expand,expand]; linear_combination (x^2-x*y)*one+(y^2-x*y-y*z+x*z)*two+
      (z^2-y*z)*three+(x*y-x*z)*first+(y*z-x*z)*last+(x*z)*all
  rw [lhs,rhs] at eq; simp only [zero_mul,mul_zero,add_zero,sub_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (positive x y z nz).ne')

/-- **Three tape cells suffice to identify both visit laws, the floor and the gain.**
Use all nonempty intervals of a tape with n cells, n at least three. Each
model has two normalized cumulative address laws: both start at zero and
end at one, and both gains are positive. The gains and floors may initially
differ between models. Every interval reading agrees exactly when the floor
and gain agree and the two cumulative tables agree throughout cuts zero to
n, in their original order or after one global exchange. No empty-interval
measurement is given; equal laws and zero cell masses are allowed. The same
identity holds algebraically even without monotonicity between the end cuts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named addresses. The two-law interval identification is local. Proved here. -/
theorem identify (n : ℕ) (size : 3 ≤ n) (P Q R S : ℕ → ℝ) (a g b h : ℝ)
    (pg : 0 < g) (hg : 0 < h) (p0 : P 0 = 0) (q0 : Q 0 = 0) (r0 : R 0 = 0) (s0 : S 0 = 0)
    (pn : P n = 1) (qn : Q n = 1) (rn : R n = 1) (sn : S n = 1) :
    (∀ i j, i < j → j ≤ n → readout P Q a g i j = readout R S b h i j) ↔
    a=b ∧ g=h ∧ ((∀ i≤n,P i=R i ∧ Q i=S i) ∨ (∀ i≤n,P i=S i ∧ Q i=R i)) := by
  constructor
  · intro obs; have first:=obs 0 1 (by decide) (by omega); have mid:=obs 1 2 (by decide) (by omega)
    have last:=obs 2 n (by omega) le_rfl; have pre:=obs 0 2 (by decide) (by omega)
    have suff:=obs 1 n (by omega) le_rfl; have full:=obs 0 n (by omega) le_rfl
    simp only [readout,p0,q0,r0,s0,pn,qn,rn,sn,sub_zero,mul_one] at first mid last pre suff full
    have ab : a=b := by
      apply floorEq (P 1) (P 2-P 1) (1-P 2) (Q 1) (Q 2-Q 1) (1-Q 2)
        (R 1) (R 2-R 1) (1-R 2) (S 1) (S 2-S 1) (1-S 2) a g b h
      · exact first
      · exact mid
      · exact last
      · simpa only [add_sub_cancel] using pre
      · convert suff using 1 <;> ring
      · convert full using 1 <;> ring
    have gh : g=h := by linarith
    have raw (i j : ℕ) (im : i≤n) (jm : j≤n) :
        (P j-P i)*(Q j-Q i)=(R j-R i)*(S j-S i) := by
      have forward (x y : ℕ) (lt : x<y) (ym : y≤n) := obs x y lt ym
      rcases lt_trichotomy i j with lt|eq|gt
      · have k:=forward i j lt jm; dsimp [readout] at k; rw [←ab,←gh] at k
        apply mul_left_cancel₀ pg.ne'; linarith
      · simp [eq]
      · have k:=forward j i gt im; dsimp [readout] at k; rw [←ab,←gh] at k
        apply mul_left_cancel₀ pg.ne'; linear_combination k
    have singles i (im : i≤n) : P i*Q i=R i*S i ∧ P i+Q i=R i+S i := by
      have l:=raw 0 i (by omega) im; have r:=raw i n im le_rfl
      simp only [p0,q0,r0,s0,sub_zero] at l; simp only [pn,qn,rn,sn] at r
      exact ⟨l,by linarith only [r,l]⟩
    have choice i (im : i≤n) : (P i=R i ∧ Q i=S i) ∨ (P i=S i ∧ Q i=R i) := by
      obtain ⟨pr,su⟩:=singles i im
      have z : (P i-R i)*(P i-S i)=0 := by linear_combination P i*su-pr
      rcases mul_eq_zero.mp z with e|e; · left; constructor <;> linarith
      right; constructor <;> linarith
    refine ⟨ab,gh,?_⟩; by_cases normal' : ∀ i≤n,P i=R i ∧ Q i=S i; · exact Or.inl normal'
    right; push Not at normal'; obtain ⟨i,im,notNormal⟩:=normal'
    rcases choice i im with same|flip
    · exact False.elim (notNormal same.1 same.2)
    · have ne : P i≠Q i := by intro eq; exact notNormal (eq.trans flip.2) (eq.symm.trans flip.1)
      intro j jm; rcases choice j jm with same|other; swap; · exact other
      have e:=raw i j im jm; rw [←flip.2,←flip.1,←same.1,←same.2] at e
      have z : (P i-Q i)*(P j-Q j)=0 := by linear_combination e
      have eq:=sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
      exact ⟨eq.trans same.2,eq.symm.trans same.1⟩
  · rintro ⟨rfl,rfl,h⟩ i j ij jn; rcases h with same|flip
    · simp [readout,(same i (by omega)).1,(same i (by omega)).2,(same j jn).1,(same j jn).2]
    · rw [readout,readout,(flip i (by omega)).1,(flip i (by omega)).2,
        (flip j jn).1,(flip j jn).2]; ring

/-- **On a two-cell tape a continuum of different detector calibrations can agree.**
The reference uses a fair first-cell probability for each visit, gain one
and floor zero. For any real t strictly between zero and one half, let the
two first-cell probabilities be one half plus t and one half minus t. Both
are interior and unequal. The gain three divided by the quantity three plus
four t squared, with the floor equal to one minus that gain, give exactly the reference readings on
all three nonempty intervals. The changed gain is positive and below one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named tape cells. The two-address ambiguity is local. Proved here. -/
theorem twoCells (t : ℝ) (tp : 0 < t) (small : t < 1 / 2) :
    let law:=fun (x : ℝ) (i : ℕ) => if i=0 then 0 else if i=1 then x else 1
    let g:=3/(3+4*t^2)
    0<g ∧ g<1 ∧ 0<1/2-t ∧ 1/2+t<1 ∧ ∀ i j,i<j → j≤2 →
      readout (law (1/2+t)) (law (1/2-t)) (1-g) g i j=readout (law (1/2)) (law (1/2)) 0 1 i j := by
  intro law g; have den : 0<3+4*t^2 := by positivity
  refine ⟨div_pos (by norm_num) den,(div_lt_one den).mpr (by nlinarith [sq_pos_of_pos tp]),
    by linarith,by linarith,?_⟩
  intro i j lt jm; interval_cases j <;> interval_cases i <;>
    norm_num [readout,law,g] at * <;> field_simp <;> ring

end SpanMeter
