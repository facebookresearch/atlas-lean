/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Characterize full-support pooling at the boundary of positive association

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68.
-/

@[expose] public section

namespace MathlibExt.Probability.PooledAssociationBoundary
open Finset

private theorem edge (u v b c s t : ℝ) (up : 0 < u) (vp : 0 < v)
    (protect : 0 ≤ (s + t) ^ 2 + (u + v) * (c - b)) :
    let l := b-s^2/u
    let h := c+t^2/v
    l ≤ h ∧ (l=h ↔ v*s=u*t ∧ (s+t)^2+(u+v)*(c-b)=0) := by
  intro l h
  have iden : (u+v)*(u*v)*(h-l) =
      (v*s-u*t)^2 + u*v*((s+t)^2+(u+v)*(c-b)) := by
    dsimp [l,h]; field_simp; ring
  have mass := mul_pos up vp
  have pos := mul_pos (add_pos up vp) mass
  have nn := mul_nonneg mass.le protect
  constructor
  · by_contra! bad
    nlinarith only [iden, mul_neg_of_pos_of_neg pos (sub_neg.mpr bad), nn, sq_nonneg (v*s-u*t)]
  · constructor
    · intro eq
      rw [eq,sub_self,mul_zero] at iden
      have both := (add_eq_zero_iff_of_nonneg (sq_nonneg _) nn).mp iden.symm
      exact ⟨by nlinarith only [both.1],(mul_eq_zero.mp both.2).resolve_left mass.ne'⟩
    · rintro ⟨eq,z⟩; rw [eq,sub_self,z] at iden; simp only [zero_pow (by decide : 2 ≠ 0),
        mul_zero,add_zero] at iden
      exact (sub_eq_zero.mp ((mul_eq_zero.mp iden).resolve_left pos.ne')).symm

/-- **A pooled covariance can just reach zero only when every crossing pair is tight.**
Use finitely many strata with strictly positive mixing weights of sum one. Their two
conditional means are $a_i,b_i$ and their conditional covariances are $s_i^2$, with
$s_i>0$. Write $X$ for the pooled first mean; some strata have first mean below it and
some above it. Suppose every pair satisfies the protection inequality: the product of
the two mean differences is at least minus the square of the sum of the two $s$ values.
Then the pooled covariance is nonnegative. It is zero precisely when no first mean is
$X$ and *every* pair straddling $X$ saturates the protection inequality and has equal
absolute first-mean displacements relative to its own $s$. In particular one tight pair
does not suffice when the pool uses additional strata. The means need not be binary
probabilities; the comparison is expressed in terms of conditional moments alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, variance formula preceding Lemma 3.27, p. 68. Vadhan uses second moments to bound
deviations. The simultaneous equality conditions for positively associated strata in one
full-support pool are proved here. -/
theorem boundary {I : Type*} [Fintype I] (a b s w : I → ℝ)
    (pos : ∀ i, 0 < s i ∧ 0 < w i) (norm : ∑ i, w i = 1)
    (safe : ∀ i j, 0 ≤ (s i + s j) ^ 2 + (a j - a i) * (b j - b i)) :
    let X := ∑ i, w i*a i
    let Y := ∑ i, w i*b i
    let cov := (∑ i, w i*(s i^2+a i*b i)) - X*Y
    (∃ i, a i < X) → (∃ j, X < a j) →
      0 ≤ cov ∧ (cov = 0 ↔ (∀ i, a i ≠ X) ∧ ∀ i j, a i < X → X < a j →
        (a j-X)*s i = (X-a i)*s j ∧ (s i+s j)^2+(a j-a i)*(b j-b i)=0) := by
  classical
  rintro X Y cov ⟨lo,hlo⟩ ⟨hi,hhi⟩
  let delta := fun i ↦ a i-X
  let slope := fun i ↦ b i+s i^2/delta i
  let L := univ.filter (fun i ↦ a i<X)
  obtain ⟨k,mem,highest⟩ := L.exists_max_image slope ⟨lo,mem_filter.mpr ⟨mem_univ _,hlo⟩⟩
  have low : a k<X := (mem_filter.mp mem).2
  have comp {i j} (hl : a i<X) (hr : X<a j) :
      slope i≤slope j ∧ (slope i=slope j ↔ (a j-X)*s i=(X-a i)*s j ∧
        (s i+s j)^2+(a j-a i)*(b j-b i)=0) := by
    have eq : (X-a i)+(a j-X)=a j-a i := by ring
    have h := edge (X-a i) (a j-X) (b i) (b j) (s i) (s j) (sub_pos.mpr hl)
      (sub_pos.mpr hr) (by rw [eq]; exact safe i j)
    have si : slope i = b i-s i^2/(X-a i) := by
      dsimp only [slope,delta]; rw [show a i-X= -(X-a i) by ring,div_neg]; ring
    rw [si]; rw [eq] at h; exact h
  let g := fun i ↦ s i^2+delta i*(b i-slope k)
  have residual (i) (ne : a i ≠ X) : g i=delta i*(slope i-slope k) := by
    dsimp only [g,slope]; field_simp [show delta i≠0 from sub_ne_zero.mpr ne]; ring
  have nn (i) : 0≤g i := by
    rcases lt_trichotomy (a i) X with l|e|r
    · rw [residual i l.ne]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l.le)
        (sub_nonpos.mpr (highest i (mem_filter.mpr ⟨mem_univ _,l⟩)))
    · dsimp [g,delta]; rw [e,sub_self,zero_mul,add_zero]; exact sq_nonneg _
    · rw [residual i r.ne']; exact mul_nonneg (sub_nonneg.mpr r.le) (sub_nonneg.mpr (comp low r).1)
  have sum : (∑ i,w i*g i)=cov := by
    have piece (i) : w i*g i = w i*(s i^2+a i*b i)-X*(w i*b i)-slope k*(w i*a i)
        + (slope k*X)*w i := by dsimp only [g,delta]; ring
    simp_rw [piece,sum_add_distrib,sum_sub_distrib,←mul_sum,norm,mul_one]
    dsimp only [cov,X,Y]; ring
  have nz (i) := mul_nonneg (pos i).2.le (nn i)
  refine ⟨sum ▸ sum_nonneg (fun i _ ↦ nz i),?_,?_⟩
  · intro zero
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nz i)).mp (sum.trans zero)
    have all (i) : g i=0 := (mul_eq_zero.mp (h i (mem_univ _))).resolve_left (pos i).2.ne'
    have non (i) : a i ≠ X := by
      intro e; have z := all i; dsimp [g,delta] at z; rw [e,sub_self,zero_mul,add_zero] at z
      exact (sq_pos_of_pos (pos i).1).ne' z
    have slopes i : slope i=slope k := by
      have z := all i; rw [residual i (non i)] at z
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (non i)))
    exact ⟨non,fun i j hl hr ↦ (comp hl hr).2.mp ((slopes i).trans (slopes j).symm)⟩
  · rintro ⟨non,pairs⟩; rw [←sum]; apply sum_eq_zero; intro i _
    have across {i j} (h : a i<X) (z : X<a j) := (comp h z).2.mpr (pairs i j h z)
    have eq : slope i=slope k := by
      rcases lt_or_gt_of_ne (non i) with l|r
      · exact (across l hhi).trans (across low hhi).symm
      · exact (across low r).symm
    rw [residual i (non i),eq,sub_self,mul_zero,mul_zero]

end MathlibExt.Probability.PooledAssociationBoundary
