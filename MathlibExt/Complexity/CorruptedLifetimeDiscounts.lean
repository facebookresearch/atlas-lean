/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Five lifetime discounts correct one arbitrary bad report, and four cannot.**
A positive two-type exponential mixture has discounted waiting-time transform $R(t)$
at $t>0$. On any five distinct positive discounts two mixtures agreeing with the same
reports except at one unspecified site apiece must coincide. Conversely, at *any*
two prescribed distinct positive discounts there are ordered, strictly interior
mixtures with different rate pairs agreeing at exactly those positive discounts.
Thus two further sites cannot guarantee correction of one report.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses finite product laws for sampling. The
one-error correction and its sharp obstruction for exponential lifetimes are proved here. -/
theorem corrupted_lifetime_discounts :
    let R := fun a b p t : ℝ => p*a/(t+a)+(1-p)*b/(t+b)
    let law := fun a b p : ℝ => 0<a ∧ a<b ∧ 0<p ∧ p<1
    (∀ a b p A B P : ℝ,law a b p → law A B P → ∀ t : Fin 5 → ℝ,Function.Injective t →
      (∀ i,0<t i) → ∀ y : Fin 5 → ℝ,∀ i j : Fin 5,(∀ v,v≠i → R a b p (t v)=y v) →
      (∀ v,v≠j → R A B P (t v)=y v) → a=A ∧ b=B ∧ p=P) ∧
      ∀ u v : ℝ,0<u → u<v → ∃ p q : ℝ,law 1 3 p ∧ law 2 4 q ∧
        ∀ t>0,R 1 3 p t=R 2 4 q t ↔ t=u ∨ t=v := by
  intro R law
  let N := fun a b p t : ℝ => a*b+(p*a+(1-p)*b)*t
  let D := fun a b t : ℝ => (t+a)*(t+b)
  have eq a b p A B P t (l : law a b p) (h : law A B P) (pt : 0<t) :
      R a b p t=R A B P t ↔ N a b p t*D A B t=N A B P t*D a b t := by
    have form a b p (w : law a b p) : R a b p t=N a b p t/D a b t := by
      dsimp only [N,R,D]; have x := add_pos pt w.1; have y := add_pos pt (w.1.trans w.2.1)
      field_simp; ring
    have dn a b p (h : law a b p) : D a b t ≠ 0 :=
      (mul_pos (add_pos pt h.1) (add_pos pt (h.1.trans h.2.1))).ne'
    rw [form _ _ _ l,form _ _ _ h,div_eq_div_iff (dn _ _ _ l) (dn _ _ _ h)]
  constructor
  · intro a b p A B P l h t inj pos y i j f g
    let v := p*a+(1-p)*b; let w := P*A+(1-P)*B
    let U := a*b*(A+B-w)-A*B*(a+b-v); let V := a*b-A*B+v*(A+B)-w*(a+b); let W := v-w
    have algebra z : N a b p z*D A B z-N A B P z*D a b z=z*(U+V*z+W*z^2) := by
      dsimp [N,D,U,V,W,v,w]; ring
    have zero k (ki : k≠i) (kj : k≠j) : U+V*t k+W*(t k)^2=0 := by
      have r := (eq _ _ _ _ _ _ _ l h (pos k)).mp ((f k ki).trans (g k kj).symm)
      have m := algebra (t k); rw [r,sub_self] at m
      exact (mul_eq_zero.mp m.symm).resolve_left (pos k).ne'
    have sites : ∀ i j : Fin 5,∃ k m n : Fin 5,k≠i ∧ k≠j ∧ m≠i ∧ m≠j ∧
        n≠i ∧ n≠j ∧ k≠m ∧ k≠n ∧ m≠n := by
      decide
    obtain ⟨k,m,n,k1,k2,m1,m2,n1,n2,km,kn,mn⟩ := sites i j
    have diff x y (ne : x≠y) (X : U+V*x+W*x^2=0) (Y : U+V*y+W*y^2=0) : V+W*(x+y)=0 := by
      apply (mul_eq_zero.mp (show (x-y)*(V+W*(x+y))=0 by linear_combination X-Y)).resolve_left
        (sub_ne_zero.mpr ne)
    have lm := diff _ _ (inj.ne km) (zero k k1 k2) (zero m m1 m2)
    have ln := diff _ _ (inj.ne kn) (zero k k1 k2) (zero n n1 n2)
    have wz := (mul_eq_zero.mp (show W*(t m-t n)=0 by linear_combination lm-ln)).resolve_right
      (sub_ne_zero.mpr (inj.ne mn))
    rw [wz,zero_mul,add_zero] at lm; have uz := zero k k1 k2; rw [wz,lm] at uz; ring_nf at uz
    have all z : N a b p z*D A B z=N A B P z*D a b z := by
      apply sub_eq_zero.mp; rw [algebra,uz,lm,wz]; ring
    have atA := all (-a); have atB := all (-b); dsimp only [N,D] at atA atB
    have e1 : (A-a)*(B-a)=0 := by
      apply (mul_eq_zero.mp (show (p*a*(b-a))*((A-a)*(B-a))=0 by
        linear_combination atA)).resolve_left
           (mul_pos (mul_pos l.2.2.1 l.1) (sub_pos.mpr l.2.1)).ne'
    have e2 : (A-b)*(B-b)=0 := by
      apply (mul_eq_zero.mp (show ((1-p)*b*(a-b))*((A-b)*(B-b))=0 by
        linear_combination atB)).resolve_left
          (mul_ne_zero (mul_pos (sub_pos.mpr l.2.2.2) (l.1.trans l.2.1)).ne'
            (sub_ne_zero.mpr l.2.1.ne))
    have par : a=A ∧ b=B := by
      rcases mul_eq_zero.mp e1 with e|e <;> rcases mul_eq_zero.mp e2 with q|q <;>
        constructor <;> linarith only [e,q,l.2.1,h.2.1]
    obtain ⟨rfl,rfl⟩ := par; dsimp only [W,v,w] at wz
    exact ⟨rfl,rfl,sub_eq_zero.mp ((mul_eq_zero.mp (show (p-P)*(a-b)=0 by
      linarith only [wz])).resolve_right
      (sub_ne_zero.mpr l.2.1.ne))⟩
  · intro u v pu uv; have pv := pu.trans uv
    let a := (1+u)*(1+v)/6; let b := (2+u)*(2+v)/2
    let c := (3+u)*(3+v)/2; let d := (4+u)*(4+v)/6
    let Z := a+c; have mass : a+c=b+d := by dsimp [a,b,c,d]; ring
    have pa : 0<a := by dsimp [a]; positivity
    have pb : 0<b := by dsimp [b]; positivity
    have pc : 0<c := by dsimp [c]; positivity
    have pd : 0<d := by dsimp [d]; positivity
    have pZ : 0<Z := add_pos pa pc
    have f : law 1 3 (a/Z) := ⟨by norm_num,by norm_num,div_pos pa pZ,
      (div_lt_one pZ).mpr (by change _<a+c; linarith)⟩
    have g : law 2 4 (b/Z) := ⟨by norm_num,by norm_num,div_pos pb pZ,
      (div_lt_one pZ).mpr (by change _<a+c; linarith)⟩
    refine ⟨_,_,f,g,?_⟩; intro t pt; rw [eq _ _ _ _ _ _ _ f g pt,←sub_eq_zero]
    have id : Z*(N 1 3 (a/Z) t*D 2 4 t-N 2 4 (b/Z) t*D 1 3 t)= -t*(t-u)*(t-v) := by
      let F := (3*Z+(a+3*(Z-a))*t)*D 2 4 t-(8*Z+(2*b+4*(Z-b))*t)*D 1 3 t
      calc _ = F := by dsimp only [F,N,D]; field_simp [pZ.ne']; ring
           _ = _ := by dsimp only [F,Z,a,b,c,D]; ring
    constructor
    · intro h; rw [h,mul_zero] at id; rcases mul_eq_zero.mp id.symm with q|q
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr pt.ne')))
      · exact Or.inr (sub_eq_zero.mp q)
    · rintro (rfl|rfl) <;> apply (mul_eq_zero.mp _).resolve_left pZ.ne' <;> simpa using id

end MathlibExt.Probability
