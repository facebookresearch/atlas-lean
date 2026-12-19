/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two off-center height ratios test and fit a symmetric Gaussian pair.**
In units of one grid spacing write $x=\exp(-1/(2v))$ for damping and
$y=\exp(a/v)$ for a positive half-separation $a$ and common variance $v$. After
dividing by the central height the value at integer $n$ is
$x^{n^2}(y^n+y^{-n})/2$. For readings $h,j$ at one and two, only the smaller
quadratic root can give $x^2$. Strict bounds on that root and on $h/x$ decide
feasibility and give the unique pair. The equal-center degeneracy is excluded.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density. The
feasibility and reconstruction test for a symmetric two-component profile from three heights is
proved here. -/
theorem gaussian_height_ratio_fit (h j : ℝ) :
    let F := fun (x y : ℝ) (n : ℕ) => x^(n*n)*(y^n+(1/y)^n)/2
    let fits := fun x y => x∈Ioo (0:ℝ) 1 ∧ 1<y ∧ F x y 1=h ∧ F x y 2=j
    let D := h^4-j; let g := h^2-sqrt D; let x := sqrt g
    let k := h/x; let y := k+sqrt (k^2-1)
    ((∃ X Y,fits X Y) ↔ 0≤D ∧ 0<g ∧ g<1 ∧ 1<k) ∧
      (∀ X Y,fits X Y → X=x ∧ Y=y) := by
  intro F fits D g x k y
  have force X Y (ok : fits X Y) : D=(h^2-X^2)^2 ∧ 0<h^2-X^2 ∧ g=X^2 ∧
      x=X ∧ k=(Y+1/Y)/2 ∧ 1<k ∧ y=Y := by
    obtain ⟨pX,pY,one,two⟩ := ok; have yp : 0<Y := zero_lt_one.trans pY
    let K := (Y+1/Y)/2; have K1 : 1<K := by
      dsimp only [K]; apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have z := (div_mul_cancel₀ 1 yp.ne'); nlinarith only [z,sq_pos_of_pos (sub_pos.mpr pY),yp]
    have a : h=X*K := by dsimp [F,K] at one ⊢; linarith only [one]
    have b : j=X^4*(2*K^2-1) := by
      dsimp [F,K] at two ⊢; field_simp [yp.ne'] at two ⊢; linear_combination -two
    have d : D=(h^2-X^2)^2 := by dsimp only [D]; rw [a,b]; ring
    have hx : X<h := by rw [a]; nlinarith only [mul_pos pX.1 (sub_pos.mpr K1)]
    have z : 0<h^2-X^2 := sub_pos.mpr (sq_lt_sq' (by linarith only [hx,pX.1]) hx)
    have gg : g=X^2 := by dsimp only [g]; rw [d,sqrt_sq z.le]; ring
    have xx : x=X := by dsimp only [x]; rw [gg,sqrt_sq pX.1.le]
    have kk : k=K := by dsimp only [k]; rw [xx,a]; field_simp [pX.1.ne']
    have yy : 0<Y-K := by
      dsimp only [K]; have l := one_div_lt_one_div_of_lt zero_lt_one pY
      have e : 1/Y<1 := by simpa only [div_one] using l
      linarith only [pY,e]
    have rad : k^2-1=(Y-K)^2 := by rw [kk]; dsimp only [K]; field_simp [yp.ne']; ring
    exact ⟨d,z,gg,xx,kk,kk ▸ K1,by dsimp only [y]; rw [rad,sqrt_sq yy.le,kk]; ring⟩
  refine ⟨⟨?_,?_⟩,fun X Y f => ?_⟩
  · rintro ⟨X,Y,f⟩; obtain ⟨d,_,gg,xx,_,kk,yy⟩ := force X Y f
    have p := f.1; refine ⟨d ▸ sq_nonneg _,gg ▸ sq_pos_of_pos p.1,?_,kk⟩
    rw [gg]; nlinarith only [mul_pos (sub_pos.mpr p.2) (add_pos one_pos p.1)]
  · rintro ⟨pD,pg,lg,pk⟩; have px : 0<x := sqrt_pos.mpr pg; have x2 : x^2=g := sq_sqrt pg.le
    have rad : 0≤k^2-1 := by
      nlinarith only [mul_pos (sub_pos.mpr pk) (show 0<k+1 by linarith only [pk])]
    have py : 1<y := lt_of_lt_of_le pk (le_add_of_nonneg_right (sqrt_nonneg _))
    have y2 : y^2-2*k*y+1=0 := by dsimp only [y]; linear_combination sq_sqrt rad
    have yy : y+1/y=2*k := by field_simp [(zero_lt_one.trans py).ne']; linear_combination y2
    have h1 : x*k=h := by dsimp only [k]; field_simp [px.ne']
    have dj : j=2*h^2*g-g^2 := by
      dsimp only [g]; have e := sq_sqrt pD; dsimp only [D] at e ⊢; linear_combination e
    refine ⟨x,y,⟨px,by nlinarith only [x2,lg,sqrt_nonneg g,sq_nonneg (x-1)]⟩,py,?_,?_⟩
    · dsimp [F]; simp only [pow_one]; rw [yy]; linarith only [h1]
    · have y4 : y^2+(1/y)^2=4*k^2-2 := by
        have one := div_mul_cancel₀ 1 (zero_lt_one.trans py).ne'
        linear_combination (y+1/y+2*k)*yy-2*one
      change x^4*(y^2+(1/y)^2)/2=j; rw [y4,dj,←x2,←h1]; ring
  · obtain ⟨_,_,_,xx,_,_,yy⟩ := force X Y f; exact ⟨xx.symm,yy.symm⟩

end MathlibExt.Probability
