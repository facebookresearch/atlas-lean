/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Three parity probes identify a nondegenerate two-rate noise mixture.**
Mix two cube-noise operators at ordered rates $a<b$, giving the first weight $0<p<1$.
Read the diagonal Walsh response on parities of degrees one, two and three. Writing these
as $u,v,w$, the variance $v-u^2$ is positive and $(w-uv)/(v-u^2)=a+b$. The product is
$(a+b)u-v$. These values fix both ordered roots and the weight $(b-u)/(b-a)$ uniquely.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the Fourier expansion of the single-rate
noise operator. For an unknown mixture of two distinct rates, the three-probe inversion formulas
and identifiability of the ordered parameters are proved here; the book is not credited with
this inverse problem. -/
theorem two_rate_cube_noise_identification (a b p : ℝ) (ab : a < b) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let M := fun l h t (f : BoolCube 3 → ℝ) x => t*boolNoiseOp l f x+(1-t)*boolNoiseOp h f x
    let R := fun l h t (S : Finset (Fin 3)) => boolFourierCoeff 3 (M l h t (cubeChi 3 S)) S
    let probes := fun l h t => (R l h t {0},R l h t {0,1},R l h t univ)
    let (u,v,w) := probes a b p
    0<v-u^2 ∧ (w-u*v)/(v-u^2)=a+b ∧ (a+b)*u-v=a*b ∧ (b-u)/(b-a)=p ∧
      ∀ l h t : ℝ,l<h → t∈Set.Ioo (0:ℝ) 1 → (probes l h t=probes a b p ↔ l=a ∧ h=b ∧ t=p) := by
  classical
  intro M R probes
  have eval l h t S : R l h t S=t*l^(S.card)+(1-t)*h^(S.card) := by
    dsimp only [R,M]
    rw [boolFourierCoeff_add,boolFourierCoeff_const_mul,boolFourierCoeff_const_mul,
      boolFourierCoeff_boolNoiseOp,boolFourierCoeff_boolNoiseOp,boolFourierCoeff_cubeChi]; simp
  let U := fun l h t : ℝ => t*l+(1-t)*h
  let V := fun l h t : ℝ => t*l^2+(1-t)*h^2
  let W := fun l h t : ℝ => t*l^3+(1-t)*h^3
  have data l h t : probes l h t=(U l h t,V l h t,W l h t) := by
    dsimp only [probes,U,V,W]; simp only [eval,card_singleton,pow_one,card_univ,Fintype.card_fin]
    norm_num
  have var l h t : V l h t-(U l h t)^2=t*(1-t)*(h-l)^2 := by dsimp [U,V]; ring
  have sum l h t (lh : l<h) (int : t∈Set.Ioo (0:ℝ) 1) :
      (W l h t-U l h t*V l h t)/(V l h t-(U l h t)^2)=l+h := by
    have nz := mul_ne_zero (mul_ne_zero int.1.ne' (sub_pos.mpr int.2).ne')
      (pow_ne_zero 2 (sub_ne_zero.mpr lh.ne'))
    rw [var,div_eq_iff nz]; dsimp [W,V,U]; ring
  have prod l h t : (l+h)*U l h t-V l h t=l*h := by dsimp [U,V]; ring
  have wt l h t (lh : l<h) : (h-U l h t)/(h-l)=t := by
    rw [div_eq_iff (sub_pos.mpr lh).ne']; dsimp [U]; ring
  rw [data]; dsimp only; refine ⟨?_,sum a b p ab hp,prod ..,wt a b p ab,?_⟩
  · rw [var]; exact mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_pos (sub_pos.mpr ab))
  · intro l h t lh int; rw [data]; constructor
    · intro eq
      have ident : U l h t=U a b p ∧ V l h t=V a b p ∧ W l h t=W a b p := by
        simpa only [Prod.mk.injEq] using eq
      obtain ⟨u,v,w⟩ := ident
      have se := sum l h t lh int; rw [u,v,w,sum a b p ab hp] at se
      have pe := prod l h t; rw [←se,u,v,prod a b p] at pe
      have roots : (l-a)*(l-b)=0 := by nlinarith only [congrArg (l * ·) se,pe]
      rcases mul_eq_zero.mp roots with r|r
      · have la := sub_eq_zero.mp r; have hb : h=b := by linarith only [la,se]
        subst l; subst h; exact ⟨rfl,rfl,(wt a b t ab).symm.trans (by rw [u,wt a b p ab])⟩
      · exfalso; linarith only [r,se,lh,ab]
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end BooleanCube
