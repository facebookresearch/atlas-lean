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
open Set

/-- **Four readings of the Fisher cost of a two-cell merge identify the hidden cells.**
At mixing weight $t$, two positive cell masses have the affine forms $a(1+tu)$ and
$b(1+tv)$, with $-1<u<v$. Record the information for estimating $t$ lost when those
two counts are combined. Readings at zero, one third, two thirds and one recover both
base masses and both relative slopes. Ordering the slopes fixes the otherwise arbitrary
cell names. The weights for any other cells need not be known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(c), p. 38, defines a squared likelihood-ratio discrepancy
for cube densities. Identification of two coarsened cells from the Fisher-information loss at
four mixture weights is proved here. -/
theorem merged_fisher_profile_inverse (a b u v A B U V : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pA : 0 < A) (pB : 0 < B) (pu : -1 < u) (pU : -1 < U) (uv : u < v) (UV : U < V) :
    let loss := fun (a b u v t : ℝ) =>
      (a*u)^2/(a*(1+t*u))+(b*v)^2/(b*(1+t*v))-(a*u+b*v)^2/(a*(1+t*u)+b*(1+t*v))
    (∀ t∈({0,1/3,2/3,1} : Finset ℝ),loss a b u v t=loss A B U V t) ↔
      a=A ∧ b=B ∧ u=U ∧ v=V := by
  classical
  intro loss
  let mid := fun a b u v : ℝ => (a*u+b*v)/(a+b)
  let scale := fun a b u v : ℝ => a*b*(v-u)^2/(a+b)
  let den := fun u m v t : ℝ => (1+t*u)*(1+t*m)*(1+t*v)
  have center a b u v (pa : 0<a) (pb : 0<b) (l : u<v) :
      u<mid a b u v ∧ mid a b u v<v := by
    constructor
    · apply (lt_div_iff₀ (add_pos pa pb)).mpr; linarith only [mul_pos pb (sub_pos.mpr l)]
    · apply (div_lt_iff₀ (add_pos pa pb)).mpr; linarith only [mul_pos pa (sub_pos.mpr l)]
  have ident a b u v (pa : 0<a) (pb : 0<b) (p : -1<u) (hr : u<v) t (ht : t∈Icc (0:ℝ) 1) :
      loss a b u v t*den u (mid a b u v) v t=scale a b u v := by
    have pos r (p : -1<r) : 0<1+t*r := by
      by_cases zero : t=0; · simp [zero]
      nlinarith only [mul_pos (lt_of_le_of_ne ht.1 (Ne.symm zero)) (show 0<r+1 by linarith),ht.2]
    have x := pos u p; have y := pos v (p.trans hr)
    let X := a*(1+t*u); let Y := b*(1+t*v)
    have pX : 0<X := mul_pos pa x; have pY : 0<Y := mul_pos pb y
    have h₁ := div_mul_cancel₀ ((a*u)^2) pX.ne'
    have h₂ := div_mul_cancel₀ ((b*v)^2) pY.ne'
    have h₃ := div_mul_cancel₀ ((a*u+b*v)^2) (add_pos pX pY).ne'
    have id : loss a b u v t*(X*Y*(X+Y))=(a*u*Y-b*v*X)^2 := by
      change ((a*u)^2/X+(b*v)^2/Y-(a*u+b*v)^2/(X+Y))*(X*Y*(X+Y))=_
      linear_combination Y*(X+Y)*h₁+X*(X+Y)*h₂-X*Y*h₃
    have md : mid a b u v*(a+b)=a*u+b*v := div_mul_cancel₀ _ (add_pos pa pb).ne'
    have eq : den u (mid a b u v) v t*(a*b*(a+b))=X*Y*(X+Y) := by
      dsimp only [den,X,Y]; linear_combination a*b*(1+t*u)*(1+t*v)*t*md
    have det : a*u*Y-b*v*X=a*b*(u-v) := by dsimp only [X,Y]; ring
    have sc : scale a b u v*(a+b)=a*b*(v-u)^2 := div_mul_cancel₀ _ (add_pos pa pb).ne'
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero pa.ne' pb.ne') (add_pos pa pb).ne')
    rw [mul_assoc,eq,id,det]; linear_combination -(a*b)*sc
  have e := center a b u v pa pb uv; have E := center A B U V pA pB UV
  let m := mid a b u v; let M := mid A B U V
  constructor
  · intro obs
    have h0 := obs 0 (by simp); have s : scale a b u v=scale A B U V := by
      have z := ident a b u v pa pb pu uv 0 (by norm_num)
      have Z := ident A B U V pA pB pU UV 0 (by norm_num)
      simp only [den,zero_mul,add_zero,mul_one] at z Z
      exact z.symm.trans (h0.trans Z)
    have positive : 0<scale a b u v :=
      div_pos (mul_pos (mul_pos pa pb) (sq_pos_of_pos (sub_pos.mpr uv))) (add_pos pa pb)
    have atT t (mem : t∈({0,1/3,2/3,1} : Finset ℝ)) (ht : t∈Icc (0:ℝ) 1) :
        den u m v t=den U M V t := by
      have l := ident a b u v pa pb pu uv t ht; have r := ident A B U V pA pB pU UV t ht
      rw [←s,←obs t mem] at r; have nz : loss a b u v t≠0 := by
        intro eq; rw [eq,zero_mul] at l; exact positive.ne' l.symm
      exact mul_left_cancel₀ nz (l.trans r.symm)
    have i := atT (1/3) (by simp) (by norm_num); have j := atT (2/3) (by simp) (by norm_num)
    have k := atT 1 (by simp) (by norm_num); dsimp only [den] at i j k
    have poly t : (t-u)*(t-m)*(t-v)=(t-U)*(t-M)*(t-V) := by
      linear_combination (-(9*t^2+45*t/2+27/2))*i+(9*t^2/2+18*t+27/2)*j-(t^2+9*t/2+9/2)*k
    have roots t : (t=u ∨ t=m ∨ t=v) ↔ (t=U ∨ t=M ∨ t=V) := by
      simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using (congrArg (· = 0) (poly t)).to_iff
    change u<m ∧ m<v at e; change U<M ∧ M<V at E
    have lo : u=U := by
      rcases (roots u).mp (Or.inl rfl) with h|h|h <;>
        rcases (roots U).mpr (Or.inl rfl) with H|H|H <;>
          linarith only [h,H,e.1,e.2,E.1,E.2]
    have hi : v=V := by
      rcases (roots v).mp (Or.inr (Or.inr rfl)) with h|h|h <;>
        rcases (roots V).mpr (Or.inr (Or.inr rfl)) with H|H|H <;>
          linarith only [h,H,e.1,e.2,E.1,E.2]
    have me : m=M := by rcases (roots m).mp (Or.inr (Or.inl rfl)) with h|h|h <;>
                          linarith only [h,e.1,e.2,lo,hi]
    have normal a b u v (p : 0<a+b) : scale a b u v=(a+b)*(mid a b u v-u)*(v-mid a b u v) := by
      dsimp only [scale,mid]; field_simp [p.ne']; ring
    rw [normal _ _ _ _ (add_pos pa pb),normal _ _ _ _ (add_pos pA pB)] at s
    change (a+b)*(m-u)*(v-m)=(A+B)*(M-U)*(V-M) at s; rw [←me,←lo,←hi] at s
    have tot := mul_right_cancel₀ (sub_pos.mpr e.2).ne' s
    have sum := mul_right_cancel₀ (sub_pos.mpr e.1).ne' tot
    have cm : m*(a+b)=a*u+b*v := div_mul_cancel₀ _ (add_pos pa pb).ne'
    have cM : M*(A+B)=A*U+B*V := div_mul_cancel₀ _ (add_pos pA pB).ne'
    rw [←lo,←hi,←sum,←me,cm] at cM
    have aa : a=A := by apply mul_right_cancel₀ (sub_pos.mpr uv).ne'; linear_combination v*sum-cM
    exact ⟨aa,by linarith only [sum,aa],lo,hi⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; exact fun _ _ => rfl

end MathlibExt.Probability
