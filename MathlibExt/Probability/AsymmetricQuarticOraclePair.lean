/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Two oracle probes balancing two moment errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. The continuous
polynomial model and its asymmetric minimax design are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AsymmetricQuarticOraclePair

/-- **Uniform-mean bias on a cubic/quartic perturbation at two oracle probes.**
The sites are $-u,v$ and their respective weights are $w,1-w$. For perturbation
$Ax^3+Bx^4$ the target mean on the symmetric unit interval is $B/5$. Rules exact
on constants, lines and quadratics thus have this bias on the whole quartic class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an oracle average. The continuous
symmetric-interval bias at two nodes is defined here. -/
noncomputable def bias (u v w A B : ℝ) := w*(A*(-u)^3+B*u^4)+(1-w)*(A*v^3+B*v^4)-B/5

/-- **The optimal quadratic-exact pair is asymmetric for mixed cubic and quartic loss.**
Use a negative and a positive probe in the unit interval about zero with positive
weights summing to one. Impose exact first and second moments of the uniform law.
Worst absolute bias over the coefficient one-ball is minimized at a strictly positive
absolute node imbalance $k$, the positive root of $k^2+k=4/15$. The best bias is
$k/3$. The positive imbalance and its reflection are both realized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. The
mixed-moment bias envelope and its asymmetric two-node minimizers are derived here. -/
theorem minimax :
    let ok := fun u v w : ℝ ↦ 0<u ∧ u≤1 ∧ 0<v ∧ v≤1 ∧ 0<w ∧ w<1 ∧ -w*u+(1-w)*v=0 ∧
      w*u^2+(1-w)*v^2=1/3
    let k := (Real.sqrt (31/15)-1)/2
    let loss := fun u v w ↦ {z | ∃ A B : ℝ,|A|+|B|≤1 ∧ z=|bias u v w A B|}
    let R := fun d : ℝ ↦ max (|d|/3) (|d^2/3-4/45|)
    (∀ u v w,ok u v w → IsGreatest (loss u v w) (R (v-u)) ∧ k/3≤R (v-u) ∧
      (R (v-u)=k/3 ↔ |v-u|=k)) ∧ ∃ u v w,ok u v w ∧ ok v u (1-w) ∧ v-u=k := by
  intro ok k loss R
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤31/15); have nn := Real.sqrt_nonneg (31/15 : ℝ)
  have kr : k^2+k=4/15 := by dsimp [k]; nlinarith only [root]
  have pk : 0<k := by dsimp [k]; nlinarith only [root,nn]
  have sk : k<2/3 := by nlinarith only [kr,sq_nonneg k]
  have minmax d : k/3≤R d ∧ (R d=k/3 ↔ |d|=k) := by
    have f := le_max_left (|d|/3) (|d^2/3-4/45|); have g := le_max_right (|d|/3) (|d^2/3-4/45|)
    have neg := neg_le_abs (d^2/3-4/45); change |d|/3≤R d at f; change _≤R d at g
    have sq := sq_abs d
    have strict (h : |d|<k) : k/3<R d := by
      have q := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg pk (abs_nonneg d))
      nlinarith only [q,sq,kr,g,neg]
    have atK (h : |d|=k) : R d=k/3 := by
      have h2 : d^2=k^2 := by rw [←h,sq_abs]
      dsimp [R]; rw [h,h2,show k^2/3-4/45= -(k/3) by linarith,abs_neg,
        abs_of_pos (by positivity),max_self]
    rcases lt_trichotomy |d| k with l|l|l
    · exact ⟨(strict l).le,⟨fun e ↦ (ne_of_gt (strict l) e).elim,fun e ↦ (l.ne e).elim⟩⟩
    · exact ⟨(atK l).ge,⟨fun _ ↦ l,atK⟩⟩
    · exact ⟨by linarith,⟨by intro e; linarith,fun e ↦ (l.ne' e).elim⟩⟩
  constructor
  · intro u v w h; obtain ⟨_,_,_,_,_,_,m1,m2⟩ := h
    have prod : u*v=1/3 := by linear_combination m2-(v-u)*m1
    have formula A B : bias u v w A B=A*((v-u)/3)+B*((v-u)^2/3-4/45) := by
      dsimp [bias]; linear_combination (A*(u^2-u*v+v^2)+B*(v-u)*(u^2+v^2))*m1+
        (A*(v-u)+B*((v-u)^2+u*v+1/3))*prod
    let a := (v-u)/3; let b := (v-u)^2/3-4/45
    have ra : |a|=|v-u|/3 := by dsimp [a]; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    refine ⟨⟨?_,?_⟩,minmax _⟩
    · by_cases e : |b|≤|a|
      · refine ⟨1,0,by norm_num,?_⟩; rw [formula]; change R (v-u)=|1*a+0*b|
        simp only [one_mul,zero_mul,add_zero]; dsimp only [R]; rw [←ra]; exact max_eq_left e
      · refine ⟨0,1,by norm_num,?_⟩; rw [formula]; change R (v-u)=|0*a+1*b|
        simp only [zero_mul,one_mul,zero_add]; dsimp only [R]; rw [←ra]
        exact max_eq_right (le_of_not_ge e)
    · rintro z ⟨A,B,sum,rfl⟩; rw [formula]; change |A*a+B*b|≤R (v-u)
      have L : |a|≤R (v-u) := ra.trans_le (le_max_left ..); have H : |b|≤R (v-u) := le_max_right ..
      calc _ ≤ |A*a|+|B*b| := abs_add_le ..
           _ = |A| * |a| + |B| * |b| := by rw [abs_mul,abs_mul]
           _ ≤ (|A|+|B|)*R (v-u) := by rw [add_mul]; gcongr
           _ ≤ R (v-u) := mul_le_of_le_one_left ((abs_nonneg a).trans L) sum
  · let t := Real.sqrt (k^2+4/3); have sq : t^2=k^2+4/3 := Real.sq_sqrt (by positivity)
    have nt : 0≤t := Real.sqrt_nonneg _; have big : k<t := by nlinarith only [sq,nt,pk]
    let u := (t-k)/2; let v := (t+k)/2; let w := v/t
    have pu : 0<u := by dsimp [u]; linarith
    have pv : 0<v := by dsimp [v]; linarith
    have sum : u+v=t := by dsimp [u,v]; ring
    have p : u*v=1/3 := by dsimp [u,v]; nlinarith only [sq]
    have uv : v≤1 := by
      dsimp [v]; by_contra! e
      nlinarith only [sq,sk,mul_pos (show 0<t-(2-k) by linarith) (show 0<t+(2-k) by linarith)]
    have uu : u≤1 := by dsimp [u,v] at *; linarith only [uv,pk]
    have pt : 0<t := pk.trans big
    have ww : 0<w := div_pos pv pt; have W : w<1 := (div_lt_one pt).mpr (by linarith)
    have eq : -w*u+(1-w)*v=0 := by dsimp [w]; field_simp; linear_combination -v*sum
    have var : w*u^2+(1-w)*v^2=1/3 := by linear_combination p+(v-u)*eq
    refine ⟨u,v,w,⟨pu,uu,pv,uv,ww,W,eq,var⟩,⟨pv,uv,pu,uu,by linarith,by linarith,by linarith,?_⟩,?_⟩
    · linear_combination var
    · dsimp [u,v]; ring

end MathlibExt.Probability.AsymmetricQuarticOraclePair
