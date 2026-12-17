/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private noncomputable def shape (t : ℝ) := klFun (1 + t) + klFun (1 - t)

private lemma shape_convex : ConvexOn ℝ (Set.Icc 0 1) shape := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨x0,x1⟩ := hx; obtain ⟨y0,y1⟩ := hy
  have h1 := convexOn_klFun.2 (x := 1+x) (y := 1+y)
    (by simp; linarith) (by simp; linarith) ha hb hab
  have h2 := convexOn_klFun.2 (x := 1-x) (y := 1-y)
    (by simp; linarith) (by simp; linarith) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢; dsimp only [shape]
  rw [show 1+(a*x+b*y) = a*(1+x)+b*(1+y) by linarith,
    show 1-(a*x+b*y) = a*(1-x)+b*(1-y) by linarith]; linarith

private noncomputable def jsTerm (a b : ℝ) := a*log (2*a/(a+b)) + b*log (2*b/(a+b))

private lemma atom (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    jsTerm a b = ((a+b)/2)*shape (|a-b|/(a+b)) := by
  by_cases h : a+b = 0
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [a0,b0,jsTerm]
  let u := (a-b)/(a+b)
  have pos := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have flip : shape |u| = shape u := by
    rcases abs_choice u with e | e <;> rw [e]; simp [shape,sub_eq_add_neg,add_comm]
  rw [show |a-b|/(a+b) = |u| by dsimp [u]; rw [abs_div,abs_of_pos pos],flip]
  have plus : 1+u = 2*a/(a+b) := by dsimp [u]; field_simp; ring
  have minus : 1-u = 2*b/(a+b) := by dsimp [u]; field_simp; ring
  dsimp only [jsTerm,shape,klFun]; rw [plus,minus]
  generalize log (2*a/(a+b)) = x; generalize log (2*b/(a+b)) = y; field_simp; ring

/-- **Sharp Jensen–Shannon bounds at fixed total variation.** For two probability masses $p,q$
on a finite alphabet, let $t=\frac12\sum_i|p_i-q_i|$ and let $J$ be the sum in nats of their
KL divergences to the midpoint law. Put $F(t)=(1+t)\log(1+t)+(1-t)\log(1-t)$, with zero
logarithmic terms counted as zero. Then $F(t)\le J\le 2t\log 2$. For every $0\le t\le1$,
each endpoint is attained: the lower one by interchanging two binary probabilities and the
upper one by laws with one common atom and disjoint remaining mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.6, (7.39), p. 133, gives the sharp bounds with the sum normalization in
(7.8), p. 117. This formalization verifies the displayed binary and three-point witnesses for
every total variation in $[0,1]$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sharp_jensen_shannon_variation :
    let F := fun t : ℝ => (1+t)*log (1+t)+(1-t)*log (1-t)
    let J := fun a b : ℝ => a*log (2*a/(a+b))+b*log (2*b/(a+b))
    (∀ {X : Type} [Fintype X] (p q : X → ℝ), (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
      ∑ x, p x = 1 → ∑ x, q x = 1 →
      let t := (∑ x, |p x-q x|)/2
      F t ≤ ∑ x, J (p x) (q x) ∧ (∑ x, J (p x) (q x)) ≤ 2*t*log 2) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let a := (1+t)/2; let b := (1-t)/2
      |a-b| = t ∧ J a b + J b a = F t ∧
      (|t-0|+|0-t|+|(1-t)-(1-t)|)/2 = t ∧ J t 0 + J 0 t + J (1-t) (1-t) = 2*t*log 2 := by
  intro F J
  have same (t) : shape t = F t := by dsimp [shape,F,klFun]; ring
  have zero : shape 0 = 0 := by simp [shape,klFun_one]
  have one : shape 1 = 2*log 2 := by norm_num [shape,klFun]; ring
  constructor
  · intro X _ p q hp hq pn qn t
    let m := fun x => (p x+q x)/2
    let z := fun x => |p x-q x|/(p x+q x)
    have zm (x) : z x ∈ Set.Icc 0 1 := by
      refine ⟨div_nonneg (abs_nonneg _) (add_nonneg (hp _) (hq _)),?_⟩
      by_cases h : p x+q x = 0
      · simp [z,h]
      · apply (div_le_one (lt_of_le_of_ne (add_nonneg (hp _) (hq _)) (Ne.symm h))).mpr
        exact abs_le.mpr ⟨by linarith [hp x],by linarith [hq x]⟩
    have mn : ∑ x, m x = 1 := by dsimp [m]; rw [← sum_div,sum_add_distrib,pn,qn]; norm_num
    have mean : ∑ x, m x*z x = t := by
      dsimp only [t]; rw [sum_div]; apply sum_congr rfl; intro x _
      by_cases h : p x+q x = 0
      · have p0 : p x = 0 := by linarith [hp x,hq x]
        have q0 : q x = 0 := by linarith [hp x,hq x]
        simp [m,z,p0,q0]
      · dsimp [m,z]; field_simp
    have eq (x) : J (p x) (q x) = m x*shape (z x) := atom _ _ (hp _) (hq _)
    simp_rw [eq]; rw [← same]
    have m0 x : 0 ≤ m x := div_nonneg (add_nonneg (hp x) (hq x)) (by norm_num)
    have j := shape_convex.map_sum_le (fun x (_ : x ∈ univ) => m0 x)
      mn (fun x _ => zm x)
    simp only [smul_eq_mul,mean] at j
    refine ⟨j,?_⟩
    have chord (x) : shape (z x) ≤ (z x)*(2*log 2) := by
      have h := shape_convex.2 (x := 0) (y := 1) (by simp) (by simp)
        (sub_nonneg.mpr (zm x).2) (zm x).1 (sub_add_cancel 1 (z x))
      simpa [zero,one] using h
    have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (chord x)
      (m0 x)
    change _ ≤ ∑ x, m x*(z x*(2*log 2)) at h; simp only [← mul_assoc,← sum_mul,mean] at h
    linarith
  · intro t ht ht' a b
    have ab : a+b = 1 := by dsimp [a,b]; ring
    have diff : a-b = t := by dsimp [a,b]; ring
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hb : 0 ≤ b := by dsimp [b]; linarith
    change _ ∧ jsTerm a b + jsTerm b a = _ ∧ _ ∧ jsTerm t 0 + jsTerm 0 t + jsTerm (1-t) (1-t) = _
    rw [atom a b ha hb,atom b a hb ha,abs_sub_comm b a,add_comm b a,ab,diff,abs_of_nonneg ht]
    have diag (u : ℝ) : jsTerm u u = 0 := by
      by_cases h : u = 0
      · simp [h,jsTerm]
      · simp [jsTerm,show 2*u/(u+u) = 1 by field_simp; ring]
    rw [diag,atom t 0 ht (le_refl _),atom 0 t (le_refl _) ht]
    rcases ht.eq_or_lt with h | h
    · rw [← h]; norm_num [zero,same,F,shape,klFun]
    · simp [h.ne',abs_of_nonneg ht,one,same]; constructor <;> ring_nf

end InformationTheory
