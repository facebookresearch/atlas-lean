/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **The risk price of moving a threshold bit away from a folded sum's center.**
Two independent unit uniforms are observed only through the absolute difference and the
absolute displacement of their sum from one. On a reflection pair the two possible products
have midpoint $(1+a^2-d^2)/4$, where $a$ and $d$ are the folded sum and difference. Add one
bit reporting whether the signed displacement reaches $q\in[0,1]$. The bit separates the
pair only for $a\ge q$. The sharp mean squared error is $q^3/6-q^4/8$: a central cut costs
nothing, the uninformative endpoint costs $1/24$, and every move outward strictly raises risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent unit-uniform samples).
Proved here: the squared-error cost of a misplaced extra bit after folding the two readings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_product_threshold_risk :
    let mid := fun a d : ℝ => (1+a^2-d^2)/4
    let pair := fun (a d q z₀ z₁ : ℝ) => let m := mid a d
      (((if q≤ -a then z₁ else z₀)-(m-a/2))^2+((if q≤a then z₁ else z₀)-(m+a/2))^2)/2
    let R := fun q : ℝ => ∫ a in (0:ℝ)..q,2*(1-a)*(a^2/4)
    (∀ x y : ℝ,mid |x+y-1| |x-y|=(x*y+(1-x)*(1-y))/2 ∧
      |x*y-(1-x)*(1-y)|=|x+y-1|) ∧
      (∀ a>0,∀ d q : ℝ,0≤q → let m := mid a d
        let lo := if q≤a then m-a/2 else m
        (∀ z₀ z₁,pair a d q lo (m+a/2)≤pair a d q z₀ z₁) ∧
          pair a d q lo (m+a/2)=(if a<q then a^2/4 else 0) ∧
          (∀ z₀ z₁,pair a d q z₀ z₁=0 ↔ q≤a ∧ z₀=m-a/2 ∧ z₁=m+a/2)) ∧
      (∀ q : ℝ,R q=q^3/6-q^4/8) ∧ R 0=0 ∧ R 1=1/24 ∧ StrictMonoOn R (Icc 0 1) ∧
      ∀ q∈Icc (0:ℝ) 1,∀ d : ℝ,
        let err := fun a : ℝ => 2*(1-a)*(pair a d q
          (if q≤a then mid a d-a/2 else mid a d) (mid a d+a/2))
        (∫ a in (0:ℝ)..q,err a)+(∫ a in q..1,err a)=R q := by
  intro mid pair R
  have val q : R q=q^3/6-q^4/8 := by
    dsimp only [R]; have row a : 2*(1-a)*(a^2/4)=(1/2:ℝ)*a^2-(1/2:ℝ)*a^3 := by ring
    simp_rw [row]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul,
      integral_pow]; norm_num; ring
  refine ⟨?_,?_,val,by rw [val]; norm_num,by rw [val]; norm_num,?_,?_⟩
  · intro x y; dsimp only [mid]; rw [sq_abs,sq_abs,show x*y-(1-x)*(1-y)=x+y-1 by ring]
    constructor <;> ring
  · intro a ap d q hq m lo
    have lower : ¬q≤ -a := by linarith only [ap,hq]
    by_cases e : q≤a
    · have cost (u v : ℝ) : pair a d q u v=((u-(m-a/2))^2+(v-(m+a/2))^2)/2 := by
        simp [pair,lower,e,m]
      have zl : lo=m-a/2 := by simp [lo,e]
      have opt : pair a d q lo (m+a/2)=0 := by rw [cost,zl]; ring
      refine ⟨?_,?_,?_⟩
      · intro u v; rw [opt,cost]; positivity
      · rw [opt,ite_eq_right (not_lt.mpr e)]
      · intro u v; rw [cost]; constructor
        · intro h; refine ⟨e,?_,?_⟩ <;>
            nlinarith only [h,sq_nonneg (u-(m-a/2)),sq_nonneg (v-(m+a/2))]
        · rintro ⟨_,rfl,rfl⟩; ring
    · have cost (u v : ℝ) : pair a d q u v=(u-m)^2+a^2/4 := by
        dsimp only [pair]; simp only [ite_eq_right e,ite_eq_right lower]; dsimp only [m]; ring
      have opt : pair a d q lo (m+a/2)=a^2/4 := by rw [cost,show lo=m by simp [lo,e]]; ring
      refine ⟨?_,?_,?_⟩
      · intro u v; rw [opt,cost]; linarith only [sq_nonneg (u-m)]
      · rw [opt,ite_eq_left (lt_of_not_ge e)]
      · intro u v; rw [cost]; exact iff_of_false (ne_of_gt (by positivity)) (fun h => e h.1)
  · have der q : HasDerivAt R (q^2*(1-q)/2) q := by
      have eq : R=fun x : ℝ => x^3/6-x^4/8 := funext val; rw [eq]
      convert (((hasDerivAt_id q).pow 3).div_const 6).sub
        (((hasDerivAt_id q).pow 4).div_const 8) using 1 <;> first | rfl | simp; ring
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(der x).deriv]
    exact div_pos (mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  · intro q hq d err
    have inside : (∫ a in (0:ℝ)..q,err a)=R q := by
      apply intervalIntegral.integral_congr_Ioo_of_le hq.1; intro a ha
      have no : ¬q≤ -a := by linarith only [hq.1,ha.1]
      dsimp only [err,pair]; simp only [ite_eq_right no,ite_eq_right ha.2.not_ge]; ring
    have outside : (∫ a in q..1,err a)=∫ _ in q..1,(0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hq.2; intro a ha
      have no : ¬q≤ -a := by linarith only [hq.1,ha.1]
      dsimp only [err,pair]; rw [ite_eq_right no,ite_eq_left ha.1.le,ite_eq_left ha.1.le]; ring
    rw [inside,outside]; simp

end InformationTheory
