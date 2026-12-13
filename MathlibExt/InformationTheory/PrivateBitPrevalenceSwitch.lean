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
open Set

/-- **The best group-private binary forecast uses one of the two group prevalences as its quota.**
A binary outcome has prevalences $0<p<q<1$ in two groups of weights $w,1-w$ with $0<w<1$.
Release just one bit, with the same positive-report probability $0<r<1$ in both groups so that
the bit reveals no group information. Orient the bit to have nonnegative covariance with the
outcome. Let $m=wp+(1-w)q$. The greatest reduction in squared prediction risk from using
the reported bit is the larger of $A=p(1-m)^2/(1-p)$ and $B=(1-q)m^2/q$. The only quotas
attaining this ceiling are $p$ when $A\ge B$ and $q$ when $B\ge A$, including both in a tie.
Randomized extraction within each group cannot introduce another optimal quota.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.14, p. 177, poses an information bottleneck with a finite signal.
Proved here: the exact common report quotas for a group-independent binary forecast.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem private_bit_prevalence_switch (p q w : ℝ) (pp : 0 < p) (pq : p < q)
    (qu : q < 1) (wi : w ∈ Ioo (0 : ℝ) 1) :
    let m := w*p+(1-w)*q; let A := p*(1-m)^2/(1-p); let B := (1-q)*m^2/q
    let M := max A B; let cov := fun r x y : ℝ => w*x+(1-w)*y-r*m
    let ok := fun r f x : ℝ => 0≤x ∧ r+f-1≤x ∧ x≤r ∧ x≤f
    let gain := fun r x y => (cov r x y)^2/(r*(1-r))
    ∀ r∈Ioo (0:ℝ) 1,(∀ x y,ok r p x → ok r q y → 0≤cov r x y → gain r x y≤M) ∧
      ((∃ x y,ok r p x ∧ ok r q y ∧ 0≤cov r x y ∧ gain r x y=M) ↔
        (r=p ∧ B≤A) ∨ (r=q ∧ A≤B)) := by
  intro m A B M cov ok gain r ri
  have pu := pq.trans qu; have qp := pp.trans pq; have wp := wi.1; have wu := sub_pos.mpr wi.2
  have mp : 0<m := add_pos (mul_pos wp pp) (mul_pos wu qp)
  have mu : m<1 := by
    dsimp only [m]; nlinarith only [mul_pos wp (sub_pos.mpr pu),mul_pos wu (sub_pos.mpr qu)]
  have aP : 0<A := div_pos (mul_pos pp (sq_pos_of_pos (sub_pos.mpr mu))) (sub_pos.mpr pu)
  have ma : A≤M := le_max_left _ _; have mb : B≤M := le_max_right _ _; have mP := aP.trans_le ma
  let G := fun r => gain r (min r p) (min r q)
  have low t (ti : t∈Ioo (0:ℝ) 1) (le : t≤p) : G t=t*(1-m)^2/(1-t) := by
    dsimp only [G,gain,cov]; rw [min_eq_left le,min_eq_left (le.trans pq.le)]
    field_simp [ti.1.ne',(sub_pos.mpr ti.2).ne']; ring
  have high t (ti : t∈Ioo (0:ℝ) 1) (le : q≤t) : G t=(1-t)*m^2/t := by
    dsimp only [G,gain,cov]; rw [min_eq_right (pq.le.trans le),min_eq_right le]
    change (m-t*m)^2/(t*(1-t))=_; field_simp [ti.1.ne',(sub_pos.mpr ti.2).ne']
  have gp : G p=A := low p ⟨pp,pu⟩ le_rfl; have gq : G q=B := high q ⟨qp,qu⟩ le_rfl
  have mid (pr : p<r) (rq : r<q) : G r<M := by
    let L := fun s : ℝ => w*p+(1-w)*s-s*m
    let D := fun s : ℝ => M*s*(1-s)-(L s)^2
    have lp : L p=p*(1-m) := by dsimp only [L]; ring
    have lq : L q=(1-q)*m := by dsimp only [L,m]; ring
    have d₁ : 0≤D p := by
      dsimp only [D]; rw [lp]; dsimp only [A] at ma
      nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr ((div_le_iff₀ (sub_pos.mpr pu)).mp ma))]
    have d₂ : 0≤D q := by
      dsimp only [D]; rw [lq]; dsimp only [B] at mb
      nlinarith only [mul_nonneg (sub_nonneg.mpr qu.le) (sub_nonneg.mpr ((div_le_iff₀ qp).mp mb))]
    have sec : (q-p)*D r=(q-r)*D p+(r-p)*D q+(q-p)*(r-p)*(q-r)*(M+(1-w-m)^2) := by
      dsimp only [D,L]; ring
    have pos : 0<(q-p)*D r := by rw [sec]; positivity
    dsimp only [G,gain,cov]; rw [min_eq_right pr.le,min_eq_left rq.le]
    apply (div_lt_iff₀ (mul_pos ri.1 (sub_pos.mpr ri.2))).mpr
    have value := pos_of_mul_pos_right pos (sub_nonneg.mpr pq.le); dsimp only [D,L] at value
    linarith only [value]
  have compare : G r≤M ∧ (G r=M ↔ (r=p ∧ B≤A) ∨ (r=q ∧ A≤B)) := by
    rcases lt_trichotomy r p with l|e|h
    · have lt : G r<A := by
        rw [low r ri l.le]; apply (div_lt_div_iff₀ (sub_pos.mpr ri.2) (sub_pos.mpr pu)).mpr
        nlinarith only [mul_pos (sub_pos.mpr l) (sq_pos_of_pos (sub_pos.mpr mu))]
      exact ⟨lt.le.trans ma,by simp [l.ne,(l.trans pq).ne,(lt.trans_le ma).ne]⟩
    · subst r; simp [gp,M,pq.ne]
    · rcases lt_trichotomy r q with l|e|g
      · have v := mid h l; exact ⟨v.le,by simp [h.ne',l.ne,v.ne]⟩
      · subst r; simp [gq,M,pq.ne']
      · have lt : G r<B := by
          rw [high r ri g.le]; apply (div_lt_div_iff₀ ri.1 qp).mpr
          nlinarith only [mul_pos (sub_pos.mpr g) (sq_pos_of_pos mp)]
        exact ⟨lt.le.trans mb,by simp [h.ne',g.ne',(lt.trans_le mb).ne]⟩
  have fit s (si : s∈Ioo (0:ℝ) 1) : ok r s (min r s) :=
    ⟨le_min ri.1.le si.1.le,le_min (by linarith only [si.2]) (by linarith only [ri.2]),
      min_le_left _ _,min_le_right _ _⟩
  have pos s (si : s∈Ioo (0:ℝ) 1) : r*s≤min r s := le_min
    (by nlinarith only [mul_nonneg ri.1.le (sub_nonneg.mpr si.2.le)])
    (by nlinarith only [mul_nonneg si.1.le (sub_nonneg.mpr ri.2.le)])
  have plus : 0≤cov r (min r p) (min r q) := by
    dsimp only [cov,m]; nlinarith only [mul_le_mul_of_nonneg_left (pos p ⟨pp,pu⟩) wp.le,
      mul_le_mul_of_nonneg_left (pos q ⟨qp,qu⟩) wu.le]
  have bound x y (u : ok r p x) (v : ok r q y) (n : 0≤cov r x y) : gain r x y≤G r := by
    apply div_le_div_of_nonneg_right _ (mul_pos ri.1 (sub_pos.mpr ri.2)).le
    apply (sq_le_sq₀ n plus).mpr; dsimp only [cov]; gcongr
    · exact le_min u.2.2.1 u.2.2.2
    · exact le_min v.2.2.1 v.2.2.2
  refine ⟨fun x y u v n => (bound x y u v n).trans compare.1,?_⟩; constructor
  · rintro ⟨x,y,u,v,n,e⟩; exact compare.2.mp (le_antisymm compare.1 (e ▸ bound x y u v n))
  · intro e; exact ⟨_,_,fit p ⟨pp,pu⟩,fit q ⟨qp,qu⟩,plus,compare.2.mpr e⟩

end InformationTheory
