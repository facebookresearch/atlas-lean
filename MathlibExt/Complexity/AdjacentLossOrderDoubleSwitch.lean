/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Seven jobs are necessary for two changes in the safer order of independent losses.**
Independent jobs fail with odds equal to a common positive load times their individual
positive risk weights. A service run is safe if no consecutive jobs both fail. With at
most six jobs, two orders tied at two distinct positive loads tie at every load (pad shorter
lists with zero-risk jobs). At seven, compare $(a,b,x,y,c,d,e)$ to the order swapping just
$x,y$ with $0<x<y$. Put $A=ace$, $B=c(e+a)-b(d+e)$ and $C=c-b$. The first is strictly
safer between two distinct positive tied loads, and strictly worse on either exterior
interval, exactly when $C>0$, $B<0$ and $B^2>4AC$. The regression realizes the two ties
and three strict intervals by counting actual loss patterns. The common normalization is
$\prod_i(1+t w_i)$ for load $t$ and is suppressed in both orders.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the independent product experiment. The
minimal double-switch horizon and the adjacent-swap criterion are derived here. -/
theorem adjacent_loss_order_double_switch :
    let W := fun t => fun l : List ℝ => (l.foldl (fun v x => (v.2,v.2+t*x*v.1)) ((1,1):ℝ×ℝ)).2
    (∀ u v : Fin 6 → ℝ,(∑ i,u i)=(∑ i,v i) → ∀ p q : ℝ,0<p → p<q →
      W p (List.ofFn u)=W p (List.ofFn v) → W q (List.ofFn u)=W q (List.ofFn v) →
      ∀ t : ℝ,W t (List.ofFn u)=W t (List.ofFn v)) ∧
    ∀ a b x y c d e : ℝ,0<a → 0<b → 0<x → x<y → 0<c → 0<d → 0<e →
      let A := a*c*e; let B := c*(e+a)-b*(d+e); let C := c-b
      let diff := fun t => W t [a,b,x,y,c,d,e]-W t [a,b,y,x,c,d,e]
      (∃ l>0,∃ r>l, diff l=0 ∧ diff r=0 ∧ (∀ t>0,0<diff t ↔ l<t ∧ t<r) ∧
        ∀ t>0,diff t<0 ↔ t<l ∨ r<t) ↔ 0<C ∧ B<0 ∧ 4*A*C<B^2 := by
  intro W; constructor
  · intro u v sum p q pp pq eq ep
    let V := fun (f : Fin 6 → ℝ) t => W t (List.ofFn f)
    have form (f : Fin 6 → ℝ) : ∃ a b : ℝ,∀ t : ℝ,V f t=1+t*(∑ i,f i)+t^2*(a+b*t) := by
      let i := f 0; let j := f 1; let k := f 2; let l := f 3; let m := f 4; let n := f 5
      refine ⟨i*(k+l+m+n)+j*(l+m+n)+k*(m+n)+l*n,i*k*(m+n)+i*l*n+j*l*n,?_⟩; intro t
      change W t [i,j,k,l,m,n]=_
      have sum6 : (∑ h,f h)=i+j+k+l+m+n := by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
        change i+(j+(k+(l+(m+n))))=_; ring
      rw [sum6]; dsimp only [W,List.foldl]; ring
    obtain ⟨a,b,h⟩ := form u; obtain ⟨c,d,j⟩ := form v
    have line t (pt : 0<t) (e : V u t=V v t) : a+b*t=c+d*t := by
      rw [h,j,sum] at e; apply mul_left_cancel₀ (sq_pos_of_pos pt).ne'; linarith only [e]
    have m := line _ pp eq; have n := line _ (pp.trans pq) ep
    have bd : b=d := by apply mul_right_cancel₀ (sub_ne_zero.mpr pq.ne'); linear_combination n-m
    rw [bd] at m; intro t; change V u t=V v t; rw [h,j,sum,bd,show a=c by linarith only [m]]
  · intro a b x y c d e pa pb px xy pc pd pe A B C diff
    let Q := fun t : ℝ => A*t^2+B*t+C
    have rule t : diff t=(x-y)*t^2*Q t := by dsimp only [diff,W,List.foldl,Q,A,B,C]; ring
    have pos : 0<A := by dsimp only [A]; positivity
    have roots l r (lt : l<r) (hl : Q l=0) (hr : Q r=0) : B= -A*(l+r) ∧ C=A*l*r := by
      dsimp only [Q] at hl hr
      have B0 : B= -A*(l+r) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr lt.ne); linear_combination hl-hr
      exact ⟨B0,by linear_combination hl-l*B0⟩
    constructor
    · rintro ⟨l,pl,r,lr,L,R,_,_⟩; rw [rule,mul_eq_zero] at L R
      have pr := pl.trans lr
      obtain ⟨B0,C0⟩ := roots l r lr (L.resolve_left (mul_ne_zero (sub_ne_zero.mpr xy.ne)
          (sq_pos_of_pos pl).ne'))
        (R.resolve_left (mul_ne_zero (sub_ne_zero.mpr xy.ne) (sq_pos_of_pos pr).ne'))
      rw [B0,C0]; refine ⟨by positivity,by nlinarith only [mul_pos pos (add_pos pl pr)],?_⟩
      nlinarith only [mul_pos (sq_pos_of_pos pos) (sq_pos_of_pos (sub_pos.mpr lr))]
    · rintro ⟨c0,b0,disc⟩; let z := Real.sqrt (B^2-4*A*C)
      have pz : 0<z := Real.sqrt_pos.mpr (sub_pos.mpr disc)
      have zz : z^2=B^2-4*A*C := Real.sq_sqrt (sub_pos.mpr disc).le
      have small : z< -B := (sq_lt_sq₀ pz.le (neg_pos.mpr b0).le).mp (by
        nlinarith only [zz,mul_pos pos c0])
      let l := (-B-z)/(2*A); let r := (-B+z)/(2*A)
      have w : 0<2*A := by positivity
      have pl : 0<l := div_pos (sub_pos.mpr small) w
      have lr : l<r := (div_lt_div_iff_of_pos_right w).mpr (by linarith only [pz])
      have fac t : Q t=A*(t-l)*(t-r) := by
        dsimp only [Q,l,r]; field_simp [pos.ne']; nlinarith only [zz]
      have term t (pt : 0<t) : diff t=((x-y)*t^2*A)*((t-l)*(t-r)) := by rw [rule,fac]; ring
      refine ⟨l,pl,r,lr,by rw [term l pl]; ring,by rw [term r (pl.trans lr)]; ring,?_,?_⟩
      · intro t pt; rw [term _ pt]
        have neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr xy)
          (sq_pos_of_pos pt)) pos
        rw [mul_pos_iff]
        simp only [neg.not_gt,false_and,neg,true_and,false_or,mul_neg_iff,sub_pos,sub_neg]
        constructor <;> rintro h
        · rcases h with h|h; · exact h
          linarith only [h.1,h.2,lr]
        · exact Or.inl h
      · intro t pt; rw [term _ pt]
        have neg := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr xy)
          (sq_pos_of_pos pt)) pos
        rw [mul_neg_iff]
        simp only [neg.not_gt,false_and,neg,true_and,false_or,mul_pos_iff,sub_pos,sub_neg]
        constructor
        · rintro (h|h); · exact Or.inr h.2
          exact Or.inl h.1
        · rintro (h|h); · exact Or.inr ⟨h,h.trans lr⟩
          exact Or.inl ⟨lr.trans h,h⟩

end MathlibExt.Probability
