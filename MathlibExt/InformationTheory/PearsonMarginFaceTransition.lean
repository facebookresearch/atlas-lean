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

/-- **The nearest binary table in Pearson divergence can reach a face after its margins change.**
Write $a,b,c,d>0$ for the reference masses of both successes, row only, column only and
neither; they sum to one. Prescribe new row and column margins $p,q\in[0,1]$. Let $K$ be
the sum of the four reciprocal masses and $z=(p/b+q/c-(1-p-q)/d)/K$. The unique best table
sets the joint-success mass to $z$ clipped to the feasible
interval $[\max(0,p+q-1),\min(p,q)]$. Compared with matching the margins by signed cells,
the price of nonnegativity is exactly $K$ times the squared clipping distance. An interior
solution balances the sum of the diagonal density ratios against the off-diagonal sum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.25, pp. 335–336, examines local KL geometry through a
chi-squared expansion. Proved here: the optimal finite marginal shift in Pearson divergence,
including the additional cost of a saturated cell.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pearson_margin_face_transition (a b c d p q : ℝ) (ap : 0 < a) (bp : 0 < b)
    (cp : 0 < c) (dp : 0 < d) (tot : a + b + c + d = 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let lo := max 0 (p+q-1); let hi := min p q
    let K := 1/a+1/b+1/c+1/d; let z := (p/b+q/c-(1-p-q)/d)/K
    let i := min (max lo z) hi
    let Q := fun x : ℝ => (x-a)^2/a+(p-x-b)^2/b+(q-x-c)^2/c+(1-p-q+x-d)^2/d
    let score := fun x : ℝ => x/a+(1-p-q+x)/d-(p-x)/b-(q-x)/c
    i∈Set.Icc lo hi ∧ score z=0 ∧ (∀ x,Q x=Q z+K*(x-z)^2) ∧
      (∀ x∈Set.Icc lo hi,Q i≤Q x ∧ (Q i=Q x ↔ x=i)) ∧
      Q i-Q z=K*((max (lo-z) 0)^2+(max (z-hi) 0)^2) ∧
      ((lo < z ∧ z < hi) ↔ 0 < i ∧ 0 < p-i ∧ 0 < q-i ∧ 0 < 1-p-q+i) ∧
      Q i=i^2/a+(p-i)^2/b+(q-i)^2/c+(1-p-q+i)^2/d-1 := by
  intro lo hi K z i Q score
  have kk : 0<K := by dsimp [K]; positivity
  have eqz : z*K=p/b+q/c-(1-p-q)/d := div_mul_cancel₀ _ kk.ne'
  have lh : lo≤hi := by dsimp only [lo,hi]; rw [max_le_iff]; simp only [le_min_iff]
                        exact ⟨⟨hp.1,hq.1⟩,⟨by linarith only [hq.2],by linarith only [hp.2]⟩⟩
  have inside : i∈Set.Icc lo hi := ⟨le_min (le_max_left _ _) lh,min_le_right _ _⟩
  have sd x : score x=x*K-(p/b+q/c-(1-p-q)/d) := by dsimp only [score,K]; ring
  have quad x : Q x=Q z+K*(x-z)^2 := by
    dsimp only [Q]; have eq := eqz; dsimp only [K] at eq ⊢
    field_simp [ap.ne',bp.ne',cp.ne',dp.ne'] at eq ⊢; linear_combination 2*(x-z)*eq
  have md x (hx : x∈Set.Icc lo hi) (ne : x≠i) : Q i<Q x := by
    rw [quad i,quad x,add_lt_add_iff_left,mul_lt_mul_iff_right₀ kk]
    rcases le_total z lo with l|l
    · have e : i=lo := by dsimp only [i]; rw [max_eq_left l,min_eq_left lh]
      rw [e] at ne ⊢; apply (sq_lt_sq₀ (sub_nonneg.mpr l) (sub_nonneg.mpr (l.trans hx.1))).mpr
      linarith only [lt_of_le_of_ne hx.1 (Ne.symm ne)]
    · rw [show i=min z hi by dsimp only [i]; rw [max_eq_right l]] at ne ⊢
      rcases le_total z hi with h|h
      · rw [min_eq_left h] at ne ⊢; simp only [sub_self,zero_pow (by decide : 2≠0)]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
      · rw [min_eq_right h] at ne ⊢; rw [←neg_sub z hi,←neg_sub z x,neg_sq,neg_sq]
        apply (sq_lt_sq₀ (sub_nonneg.mpr h) (sub_nonneg.mpr (hx.2.trans h))).mpr
        linarith only [lt_of_le_of_ne hx.2 ne]
  have loc : (lo < z ∧ z < hi) ↔ lo < i ∧ i < hi := by
    constructor
    · rintro ⟨l,h⟩; have e : i=z := by dsimp only [i]; rw [max_eq_right l.le,min_eq_left h.le]
      exact e ▸ ⟨l,h⟩
    · rintro ⟨l,h⟩; constructor
      · by_contra! bad; have e : i=lo := by dsimp only [i]; rw [max_eq_left bad,min_eq_left lh]
        exact (lt_irrefl lo) (e ▸ l)
      · by_contra! bad; have e : i=hi := min_eq_right (bad.trans (le_max_right _ _))
        exact (lt_irrefl hi) (e ▸ h)
  refine ⟨inside,by rw [sd,eqz,sub_self],quad,?_,?_,?_,?_⟩
  · intro x hx; by_cases h : x=i
    · subst x; simp
    · have z' := md x hx h; exact ⟨z'.le,iff_of_false z'.ne h⟩
  · rw [quad i]; dsimp only [i]; rcases le_total z lo with h|h
    · rw [max_eq_left h,min_eq_left lh,max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr (h.trans lh))]; ring
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]; rcases le_total z hi with l|l
      · rw [min_eq_left l,max_eq_right (sub_nonpos.mpr l)]; ring
      · rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l)]; ring
  · rw [loc]; constructor
    · rintro ⟨l,h⟩
      obtain ⟨a₁,a₂⟩ := max_lt_iff.mp (show max 0 (p+q-1) < i from l)
      obtain ⟨b₁,b₂⟩ := lt_min_iff.mp (show i < min p q from h)
      exact ⟨a₁,sub_pos.mpr b₁,sub_pos.mpr b₂,by linarith only [a₂]⟩
    · rintro ⟨a₁,b₁,b₂,a₂⟩
      exact ⟨max_lt a₁ (by linarith only [a₂]),lt_min (sub_pos.mp b₁) (sub_pos.mp b₂)⟩
  · dsimp only [Q]; field_simp [ap.ne',bp.ne',cp.ne',dp.ne']; linear_combination a*b*c*d*tot

end InformationTheory
