/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private lemma expand {K : Type*} [Fintype K] (z : ℝ) (w f : K → ℝ) (x : ℝ) :
      (∑ i,w i*(f i-x)^2)=(∑ i,w i*(f i-z)^2)-2*(x-z)*(∑ i,w i*(f i-z))+
        (x-z)^2*(∑ i,w i) := by
    have cell i : w i*(f i-x)^2=w i*(f i-z)^2-2*(x-z)*(w i*(f i-z))+(x-z)^2*w i := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum]

/-- **A least-squares change point gains nothing by splitting a constant run in its interior.**
Two fixed data blocks of positive total weights flank observations of common value $z$ and
positive total weight $m$. Fit a separate constant to each side after assigning a fraction
$t$ of the run to the left. The optimal levels are the two resulting weighted means. For
$0<t<1$ the minimized loss strictly exceeds the better endpoint loss unless both original
block means are $z$. In that case the loss is constant. The excess over the chord between
the endpoint losses is an explicit sum of two nonnegative reciprocal-weight terms.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 1.13, p. 27, identifies centered squared error with the
second moment minus the squared mean. The constant-run split identity is proved here. -/
theorem constant_run_split_regret {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (p : I → ℝ) (q : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (left : 0 < ∑ i, p i) (right : 0 < ∑ j, q j) (z m : ℝ) (hm : 0 < m) :
    let A := ∑ i,p i; let B := ∑ j,q j
    let d := ∑ i,p i*(a i-z); let e := ∑ j,q j*(b j-z)
    let L := fun t => A+t*m; let R := fun t => B+(1-t)*m
    let u := fun t => z+d/L t; let v := fun t => z+e/R t
    let loss := fun t x y => (∑ i,p i*(a i-x)^2)+t*m*(z-x)^2+
      (∑ j,q j*(b j-y)^2)+(1-t)*m*(z-y)^2
    let best := fun t => loss t (u t) (v t)
    (∀ t∈Icc (0:ℝ) 1,0≤best t ∧ ∀ x y,
      loss t x y=best t+L t*(x-u t)^2+R t*(y-v t)^2 ∧
      (loss t x y=best t ↔ x=u t ∧ y=v t)) ∧
      (∀ t∈Icc (0:ℝ) 1,best t-((1-t)*best 0+t*best 1)=
        t*(1-t)*m^2*(d^2/(A*(A+m)*L t)+e^2/(B*(B+m)*R t))) ∧
      ∀ t∈Ioo (0:ℝ) 1,min (best 0) (best 1)≤best t ∧
        (best t=min (best 0) (best 1) ↔ d=0 ∧ e=0) := by
  classical
  intro A B d e L R u v loss best
  let C := (∑ i,p i*(a i-z)^2)+(∑ j,q j*(b j-z)^2)
  have lpos t (h : t∈Icc (0:ℝ) 1) : 0<L t := add_pos_of_pos_of_nonneg left (mul_nonneg h.1 hm.le)
  have rpos t (h : t∈Icc (0:ℝ) 1) : 0<R t :=
    add_pos_of_pos_of_nonneg right (mul_nonneg (sub_nonneg.mpr h.2) hm.le)
  have form t (h : t∈Icc (0:ℝ) 1) x y : loss t x y=C-d^2/L t-e^2/R t+
      L t*(x-u t)^2+R t*(y-v t)^2 := by
    dsimp only [loss]; rw [expand z p a x,expand z q b y]; dsimp only [C,u,v]
    field_simp [(lpos t h).ne',(rpos t h).ne']; dsimp only [L,R,A,B,d,e]; ring
  have value t (h : t∈Icc (0:ℝ) 1) : best t=C-d^2/L t-e^2/R t := by
    dsimp only [best]; rw [form t h]; ring
  have gap t (h : t∈Icc (0:ℝ) 1) : best t-((1-t)*best 0+t*best 1)=
      t*(1-t)*m^2*(d^2/(A*(A+m)*L t)+e^2/(B*(B+m)*R t)) := by
    rw [value t h,value 0 (by norm_num),value 1 (by norm_num)]
    dsimp only [L,R]; simp only [zero_mul,one_mul,sub_zero,sub_self,add_zero]
    have reciprocal (c t : ℝ) (pc : 0<c) (pt : 0≤t) :
        (1-t)/c+t/(c+m)-1/(c+t*m)=t*(1-t)*m^2/(c*(c+m)*(c+t*m)) := by
      have ne := (add_pos_of_pos_of_nonneg pc (mul_nonneg pt hm.le)).ne'
      field_simp [pc.ne',(add_pos pc hm).ne',ne]; ring
    have rr := reciprocal B (1-t) right (sub_nonneg.mpr h.2)
    rw [show 1-(1-t)=t by ring] at rr
    linear_combination d^2*(reciprocal A t left h.1)+e^2*rr
  refine ⟨?_,gap,?_⟩
  · intro t h; have nn : 0≤best t := by
      dsimp only [best,loss]; exact add_nonneg (add_nonneg (add_nonneg
        (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))
        (mul_nonneg (mul_nonneg h.1 hm.le) (sq_nonneg _)))
        (sum_nonneg fun j _ => mul_nonneg (hq j) (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h.2) hm.le) (sq_nonneg _))
    refine ⟨nn,?_⟩; intro x y; have eq := form t h x y; rw [←value t h] at eq
    refine ⟨eq,⟨?_,?_⟩⟩
    · intro zero; have one := mul_nonneg (lpos t h).le (sq_nonneg (x-u t))
      have two := mul_nonneg (rpos t h).le (sq_nonneg (y-v t))
      constructor
      · by_contra ne
        nlinarith only [eq,zero,two,mul_pos (lpos t h) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · by_contra ne
        nlinarith only [eq,zero,one,mul_pos (rpos t h) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl,rfl⟩; rfl
  · intro t ht; have h : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have lower : min (best 0) (best 1)≤(1-t)*best 0+t*best 1 := by
      have x := mul_le_mul_of_nonneg_left (min_le_left (best 0) (best 1)) (sub_nonneg.mpr h.2)
      have y := mul_le_mul_of_nonneg_left (min_le_right (best 0) (best 1)) h.1; linarith only [x,y]
    have posT := mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (sq_pos_of_pos hm)
    have dl := mul_pos (mul_pos left (add_pos left hm)) (lpos t h)
    have dr := mul_pos (mul_pos right (add_pos right hm)) (rpos t h)
    have x := div_nonneg (sq_nonneg d) dl.le; have y := div_nonneg (sq_nonneg e) dr.le
    have eq := gap t h
    refine ⟨by linarith only [eq,lower,mul_nonneg posT.le (add_nonneg x y)],⟨?_,?_⟩⟩
    · intro zero; constructor
      · by_contra ne
        have hi := mul_pos posT (add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero ne) dl) y)
        linarith only [zero,lower,eq,hi]
      · by_contra ne
        have hi := mul_pos posT (add_pos_of_nonneg_of_pos x (div_pos (sq_pos_of_ne_zero ne) dr))
        linarith only [zero,lower,eq,hi]
    · rintro ⟨dz,ez⟩; rw [value t h,value 0 (by norm_num),value 1 (by norm_num),dz,ez]; simp

end MathlibExt.Probability
