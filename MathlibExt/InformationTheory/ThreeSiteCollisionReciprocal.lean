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

/-- **A pair of settings is redundant for a three-site collision audit at just one product.**
Three consecutive sites have positive unnormalized masses $1,x,k$, with the endpoint ratio
$k$ known. At a positive setting $t$ their weights become $1,xt,kt^2$. Only the probability
of an exact match between two independent labels is recorded; neither label is named. Two
different prescribed settings fail to identify the positive middle weight precisely when
their product is $1/k$. In that case two genuinely different positive weights can agree at
both settings. For any such rivals, these are the only positive settings where they agree.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §1.2, p. 13, defines Rényi entropy using probability power sums.
Proved here: the complete redundant-pair design and the physical two-calibration witness.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_site_collision_reciprocal (k u v : ℝ) (design : 0 < k ∧ 0 < u ∧ u < v) :
    let J := fun x t : ℝ => (1+(x*t)^2+(k*t^2)^2)/(1+x*t+k*t^2)^2
    let same := fun x y t => J x t=J y t
    ((∃ x>0,∃ y>x,same x y u ∧ same x y v) ↔ k*u*v=1) ∧
      ∀ x>0,∀ y>x,same x y u → same x y v → ∀ t>0,(same x y t ↔ t=u ∨ t=v) := by
  intro J same; obtain ⟨kp,up,uv⟩ := design; have vp := up.trans uv
  let W := fun t : ℝ => 1/t+k*t
  have wp t (tp : 0<t) : 0<W t := by dsimp only [W]; positivity
  have change' t (tp : 0<t) x (xp : 0<x) : J x t=(x^2+(W t)^2-2*k)/(x+W t)^2 := by
    dsimp only [J,W]; field_simp; ring
  have locus x y t (xp : 0<x) (xy : x<y) (tp : 0<t) :
      same x y t ↔ (W t)*(W t)^2= W t*(x*y+2*k)+k*(x+y) := by
    have yp:=xp.trans xy; dsimp only [same]; rw [change' _ tp _ xp,change' _ tp _ yp]
    rw [div_eq_div_iff (sq_pos_of_pos (add_pos xp (wp _ tp))).ne'
      (sq_pos_of_pos (add_pos yp (wp _ tp))).ne']; constructor
    · intro e; apply mul_left_cancel₀ (sub_ne_zero.mpr xy.ne); linear_combination -e/2
    · intro e; linear_combination -2*(x-y)*e
  have pin x y s t (xp : 0<x) (xy : x<y) (sp : 0<s) (tp : 0<t)
      (hs : same x y s) (ht : same x y t) : W s=W t := by
    have a:=(locus _ _ _ xp xy sp).mp hs; have b:=(locus _ _ _ xp xy tp).mp ht
    have z : (W s-W t)*((W s)^2+W s*W t+(W t)^2-(x*y+2*k))=0 := by linear_combination a-b
    have above : x*y+2*k<(W s)^2 := by
      apply lt_of_mul_lt_mul_left _ (wp s sp).le
      nlinarith only [a,mul_pos kp (add_pos xp (xp.trans xy))]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
      (by nlinarith only [above,mul_pos (wp s sp) (wp t tp),sq_nonneg (W t)]))
  have pair s t (sp : 0<s) (tp : 0<t) : W s=W t ↔ s=t ∨ k*s*t=1 := by
    dsimp only [W]; rw [show 1/s+k*s=(1+k*s^2)/s by field_simp,
      show 1/t+k*t=(1+k*t^2)/t by field_simp,div_eq_div_iff sp.ne' tp.ne']; constructor
    · intro h; have z : (s-t)*(k*s*t-1)=0 := by linear_combination h
      exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl|e); · rfl
      linear_combination (s-t)*e
  constructor
  · constructor
    · rintro ⟨x,xp,y,xy,l,r⟩
      exact ((pair u v up vp).mp (pin _ _ _ _ xp xy up vp l r)).resolve_left uv.ne
    · intro m; let w:=W u; let d:=w^2-2*k; have wpos := wp u up
      have big : 4*k≤w^2 := by
        dsimp only [w,W]; have s : (k*u+1/u)^2-4*k=(k*u-1/u)^2 := by field_simp; ring
        nlinarith only [s,sq_nonneg (k*u-1/u)]
      have dp : 0<d := by dsimp only [d]; linarith
      let x:=d/(2*w); have xp : 0<x := div_pos dp (by positivity)
      have xv : 2*w*x=d := by dsimp only [x]; field_simp [show w≠0 from wpos.ne']
      let y:=(w*d-k*x)/(w*x+k); have bot : 0<w*x+k := by positivity
      have eq : y*(w*x+k)=w*d-k*x := div_mul_cancel₀ _ bot.ne'
      have xy : x<y := by
        apply (lt_div_iff₀ bot).mpr; have ex : x<w := by
          apply (div_lt_iff₀ (by positivity : 0<2*w)).mpr; dsimp only [d]; nlinarith only [big,kp]
        have gain := mul_pos xp (add_pos dp (mul_pos wpos (sub_pos.mpr ex)))
        have eq2 := congrArg (w*·) xv; dsimp only [d] at gain ⊢
        dsimp only [d] at eq2; nlinarith only [eq2,gain]
      have eq' : w*w^2=w*(x*y+2*k)+k*(x+y) := by dsimp only [d] at eq; linear_combination -eq
      refine ⟨x,xp,y,xy,(locus _ _ _ xp xy up).mpr eq', (locus _ _ _ xp xy vp).mpr ?_⟩
      rwa [←(pair u v up vp).mpr (Or.inr m)]
  · intro x xp y xy lu lv t tp; constructor
    · intro lt; have hit:= (pair t u tp up).mp (pin _ _ _ _ xp xy tp up lt lu)
      rcases hit with h|h; · exact Or.inl h
      have q:= ((pair v u vp up).mp (pin _ _ _ _ xp xy vp up lv lu)).resolve_left uv.ne'
      right; apply mul_right_cancel₀ (mul_pos kp up).ne'; nlinarith only [h,q]
    · rintro (rfl|rfl) <;> assumption

end InformationTheory
