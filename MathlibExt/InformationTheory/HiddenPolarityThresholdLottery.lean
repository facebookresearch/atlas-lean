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

/-- **When coin polarity is hidden, the best threshold bit switches from two tails to majority.**
Three independent tosses have success probability either $p$ or $1-p$, with $0<p<1/2$ known.
Transmit whether the success count reaches one, two or three. Randomize the threshold before the
tosses and retain its identity when computing the per-panel Fisher information. Let $a,b$ be the
probabilities of thresholds one and three; the rest is assigned to majority. Maximize the
smaller information at the two possible biases. Writing $w=p(1-p)$, the optimum uses the two
outer thresholds equally and never majority if $3-23w+2w^2>0$. If the sign is negative, only
majority is optimal. At equality every mixture with $a=b$ is optimal, and no asymmetric mixture
ties. The optimal information is the larger of the majority information and the mean of the two
outer-threshold informations at $p$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses independent binary observations at a fixed bias.
Proved here: the sharp regime and all robust labelled-threshold lotteries for a three-toss panel.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hidden_polarity_threshold_lottery (p : ℝ) (bias : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let q:=1-p; let w:=p*q; let D:=3-23*w+2*w^2
    let B:=fun u d : ℝ=>d^2/(u*(1-u))
    let A:=B (1-q^3) (3*q^2); let M:=B (p^2*(3-2*p)) (6*p*q); let Z:=B (p^3) (3*p^2)
    let score:=fun a b : ℝ => min (a*A+b*Z+(1-a-b)*M) (b*A+a*Z+(1-a-b)*M)
    let V:=max ((A+Z)/2) M
    IsGreatest {v | ∃ a b : ℝ,0≤a ∧ 0≤b ∧ a+b≤1 ∧ v=score a b} V ∧
      ∀ a b : ℝ,0≤a → 0≤b → a+b≤1 →
        (score a b=V ↔ a=b ∧ (0<D → a=1/2) ∧ (D<0 → a=0)) := by
  intro q w D B A M Z score V; obtain ⟨pp,ph⟩:=bias
  have qp : 0<q := by dsimp only [q]; linarith
  have wp:=mul_pos pp qp; change 0<w at wp
  have ac : A=9*q/(p*(1+q+q^2)) := by
    dsimp only [A,B]; have e : 1-q^3=p*(1+q+q^2) := by dsimp only [q]; ring
    rw [show 1-(1-q^3)=q^3 by ring,e]; field_simp; ring
  have zc : Z=9*p/(q*(1+p+p^2)) := by
    dsimp only [Z,B]; rw [show 1-p^3=q*(1+p+p^2) by dsimp only [q]; ring]; field_simp; ring
  have mc : M=36/(3+4*w) := by
    dsimp only [M,B]; rw [show 1-p^2*(3-2*p)=q^2*(1+2*p) by dsimp only [q]; ring]
    have e : 3-2*p=1+2*q := by dsimp [q]; ring
    rw [e,show 3+4*w=(1+2*p)*(1+2*q) by dsimp [w,q]; ring]; field_simp; ring
  have farther : Z<A := by
    rw [zc,ac,div_lt_div_iff₀ (by positivity) (by positivity)]
    have e:=mul_pos (show 0<q-p by dsimp [q]; linarith) (show 0<p+q+p*q by positivity)
    nlinarith only [e]
  let P:=(A+Z)/2; have sign : (P-M)*(2*w*(3+w^2)*(3+4*w))=9*D := by
    dsimp only [P]; rw [ac,zc,mc]; field_simp; dsimp only [w,q,D]; ring
  have pos : 0<2*w*(3+w^2)*(3+4*w) := by positivity
  have poscase : 0<D ↔ M<P := by
    constructor <;> intro h <;> by_contra! rev
    · nlinarith only [h,sign,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr rev) pos.le]
    · nlinarith only [rev,sign,mul_pos (sub_pos.mpr h) pos]
  have negcase : D<0 ↔ P<M := by
    constructor <;> intro h <;> by_contra! rev
    · nlinarith only [h,sign,mul_nonneg (sub_nonneg.mpr rev) pos.le]
    · nlinarith only [rev,sign,mul_neg_of_neg_of_pos (sub_neg.mpr h) pos]
  have cert a b (ap : 0≤a) (bp : 0≤b) (sum : a+b≤1) : score a b≤V ∧
      (score a b=V ↔ a=b ∧ (0<D → a=1/2) ∧ (D<0 → a=0)) := by
    let X:=a*A+b*Z+(1-a-b)*M; let Y:=b*A+a*Z+(1-a-b)*M
    let c:=a+b; have mix : (X+Y)/2=c*P+(1-c)*M := by dsimp [X,Y,c,P]; ring
    have le1 : score a b≤(X+Y)/2 := by
      change min X Y≤_; linarith only [min_le_left X Y,min_le_right X Y]
    have le2 : (X+Y)/2≤V := by
      rw [mix]; have h:=mul_le_mul_of_nonneg_left (le_max_left P M) (add_nonneg ap bp)
      have k:=mul_le_mul_of_nonneg_left (le_max_right P M) (sub_nonneg.mpr sum)
      dsimp only [c,V,P] at *; nlinarith only [h,k]
    refine ⟨le1.trans le2,?_⟩; constructor
    · intro e; have eq:=le_antisymm le2 (e ▸ le1); have xy : X=Y := by
        have l : V≤X := e ▸ min_le_left X Y
        have r : V≤Y := e ▸ min_le_right X Y; linarith only [eq,l,r]
      have ab : a=b := by
        apply mul_right_cancel₀ (sub_pos.mpr farther).ne'
        dsimp only [X,Y] at xy; linear_combination xy
      refine ⟨ab,?_,?_⟩
      · intro d; have h:=poscase.mp d; change _=max P M at eq; rw [mix,max_eq_left h.le] at eq
        have z : (1-c)*(P-M)=0 := by linear_combination -eq
        have := (mul_eq_zero.mp z).resolve_right (sub_pos.mpr h).ne'
        dsimp only [c] at this; linarith
      · intro d; have h:=negcase.mp d; change _=max P M at eq; rw [mix,max_eq_right h.le] at eq
        have z : c*(P-M)=0 := by linear_combination eq
        have := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr h.ne)
        dsimp only [c] at this; linarith
    · rintro ⟨rfl,l,r⟩; dsimp only [score]; rw [min_self]; change _=max P M
      rcases lt_trichotomy M P with h|h|h
      · rw [l (poscase.mpr h),max_eq_left h.le]; dsimp only [P]; ring
      · rw [max_eq_right h.ge]; dsimp only [P] at h; linear_combination -2*a*h
      · rw [r (negcase.mpr h),max_eq_right h.le]; ring
  refine ⟨⟨?_,?_⟩,fun a b ap bp sum=>(cert _ _ ap bp sum).2⟩
  · by_cases z : 0≤D
    · exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,((cert _ _ (by norm_num) (by norm_num)
        (by norm_num)).2.mpr ⟨rfl,fun _=>rfl,fun h=>(not_lt.mpr z h).elim⟩).symm⟩
    · exact ⟨0,0,le_rfl,le_rfl,by norm_num,((cert _ _ le_rfl le_rfl (by norm_num)).2.mpr
        ⟨rfl,fun h=>(z h.le).elim,fun _=>rfl⟩).symm⟩
  · rintro z ⟨a,b,ap,bp,sum,rfl⟩; exact (cert _ _ ap bp sum).1

end InformationTheory
