/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem centered_change_identity (p t a f g : ℝ) :
    let one := f+g*p
    let adj := f^2+2*f*g*p+g^2*a
    let far := f^2+2*f*g*p+g^2*(p^2+t*(a-p^2))
    let run := f^3+3*f^2*g*p+f*g^2*(2*a+p^2+t*(a-p^2))+g^3*a*p
    adj-one^2=g^2*(a-p^2) ∧ far-one^2=g^2*(a-p^2)*t ∧
      run-one*(2*adj+far)+2*one^3= -(g*p)*(g^2*(a-p^2))*(1+t) := by
  dsimp only; constructor; · ring
  constructor <;> ring

/-- **An explicit four-entry change reading identifies two transition rates and a logger.**
For $a,b\in(0,1)$ put $m=2ab/(a+b)$, $d=ab-m^2$ and $t=1-a-b$, and for real $f$ and $g$
let $\mathrm{read}(a,b,f,g)=(f+gm,\ g^2d,\ g^2dt,\ -(gm)(g^2d)(1+t))$. For rates in
$(0,1)$ and nonzero $g,G$, $\mathrm{read}(a,b,f,g)=\mathrm{read}(A,B,F,G)$ holds exactly
when either $a=b$, $A=B$ and $f+ga=F+GA$, or $a\ne b$, $f=F$, $g=G$ and $(A,B)$ is $(a,b)$
or $(b,a)$. So if $a\ne b$ the reading identifies the rates up to exchange and both $f$
and $g$; if $a=b$ its last three entries vanish and only the first is fixed. The level $f$
is an arbitrary real and the gain $g$ a nonzero real of either sign.

Read as a logging model, $a,b$ are the transition probabilities of a stationary binary
chain, a logger whose decisions are independent given the chain has false-alarm
probability $f$ and hit probability $f+g$, and the four entries are the logged mean, the
centered pair readings at lags one and two, and the centered product on three consecutive
ticks. The theorem proves the statement about the explicit map, not this model. The
regression compares interior loggers that match the mean and both pair readings but differ
on three consecutive reported changes, without connecting these counts to the map.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The noisy transition-log calibration is derived here. -/
theorem change_logger_third_calibration (a b A B f F g G : ℝ)
    (p : a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1)
    (q : A ∈ Ioo (0 : ℝ) 1 ∧ B ∈ Ioo (0 : ℝ) 1) (live : g ≠ 0 ∧ G ≠ 0) :
    let mu := fun a b : ℝ => 2*a*b/(a+b)
    let cov := fun a b => a*b-(mu a b)^2
    let read := fun a b f g : ℝ =>
      let t := 1-a-b; let m := mu a b; let d := cov a b
      (f+g*m,g^2*d,g^2*d*t,-(g*m)*(g^2*d)*(1+t))
    (read a b f g=read A B F G ↔
      (a=b ∧ A=B ∧ f+g*a=F+G*A) ∨
      (a≠b ∧ f=F ∧ g=G ∧ ((a=A ∧ b=B) ∨ (a=B ∧ b=A)))) := by
  intro mu cov read
  have mpos x y (px : 0<x) (py : 0<y) : 0<mu x y := by dsimp only [mu]; positivity
  have dd x y (px : 0<x) (py : 0<y) : cov x y=0 ↔ x=y := by
    have fac : cov x y*(x+y)^2=x*y*(x-y)^2 := by
      dsimp only [cov,mu]; field_simp [(add_pos px py).ne']; ring
    constructor
    · intro h; rw [h,zero_mul,eq_comm,mul_eq_zero] at fac
      exact sub_eq_zero.mp ((sq_eq_zero_iff).mp (fac.resolve_left (mul_pos px py).ne'))
    · rintro rfl; apply mul_right_cancel₀ (sq_pos_of_pos (add_pos px px)).ne'
      simpa only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_mul] using fac
  have diag x (px : 0<x) : mu x x=x := by dsimp only [mu]; field_simp [(add_pos px px).ne']; ring
  have flip x y : mu x y=mu y x := by dsimp only [mu]; rw [add_comm x y]; ring
  constructor
  · intro h; simp only [read,Prod.mk.injEq] at h; obtain ⟨h0,h1,h2,h3⟩ := h
    by_cases e : a=b
    · subst b; have z := (dd a a p.1.1 p.1.1).mpr rfl; rw [z,mul_zero,eq_comm,mul_eq_zero] at h1
      have eq := (dd A B q.1.1 q.2.1).mp (h1.resolve_left (pow_ne_zero _ live.2))
      subst B; rw [diag a p.1.1,diag A q.1.1] at h0; exact Or.inl ⟨rfl,rfl,h0⟩
    · have nz := mul_ne_zero (pow_ne_zero 2 live.1) (fun u => e ((dd a b p.1.1 p.2.1).mp u))
      rw [←h1] at h2 h3; have sum := mul_left_cancel₀ nz h2
      have plus : 0<1+(1-a-b) := by linarith only [p.1.2,p.2.2]
      rw [←sum] at h3; have mg := neg_inj.mp (mul_right_cancel₀ nz (mul_right_cancel₀ plus.ne' h3))
      have fF : f=F := by linarith only [mg,h0]
      have ab : a*b*(mu A B)^2=A*B*(mu a b)^2 := by
        dsimp only [cov] at h1; apply mul_left_cancel₀ (pow_ne_zero 2 live.1)
        linear_combination (mu A B)^2*h1-(A*B-(mu A B)^2)*(g*mu a b+G*mu A B)*mg
      have ss : a+b=A+B := by linarith only [sum]
      dsimp only [mu] at ab; rw [←ss] at ab; field_simp [(add_pos p.1.1 p.2.1).ne'] at ab
      have prod : a*b=A*B := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ)≠0)
          (mul_pos p.1.1 p.2.1).ne') (mul_pos q.1.1 q.2.1).ne'); linear_combination -4*ab
      have root : (a-A)*(a-B)=0 := by linear_combination a*ss-prod
      have side : (a=A ∧ b=B) ∨ (a=B ∧ b=A) := by
        rcases mul_eq_zero.mp root with u|v
        · exact Or.inl ⟨sub_eq_zero.mp u,by linarith only [ss,u]⟩
        · exact Or.inr ⟨sub_eq_zero.mp v,by linarith only [ss,v]⟩
      have m : mu a b=mu A B := by dsimp only [mu]; rw [ss]; linear_combination (2/(A+B))*prod
      rw [←m] at mg; exact Or.inr ⟨e,fF,mul_right_cancel₀ (mpos _ _ p.1.1 p.2.1).ne' mg,side⟩
  · rintro (⟨rfl,rfl,h⟩|⟨_,rfl,rfl,u⟩)
    · simp only [read,(dd _ _ p.1.1 p.1.1).mpr rfl,(dd _ _ q.1.1 q.1.1).mpr rfl,
        diag _ p.1.1,diag _ q.1.1,mul_zero,zero_mul,h]
    · rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; · rfl
      dsimp only [read,cov]; rw [flip a b,mul_comm a b]; congr 1; ring

end MathlibExt.Probability
