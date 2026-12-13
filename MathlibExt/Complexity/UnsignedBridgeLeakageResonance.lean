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

/-- **Five unsigned leakage readings calibrate a four-increment walk even at double resonance.**
An iid integer step has positive masses proportional to $x,1,u/x,v/x^2$ at $-1,0,1,2$,
respectively, with $x,u,v>0$. The bridge shape parameters $u,v$ are given (zero-endpoint
path ratios against all holds for a cancelling pair and a $+2,-1,-1$ triple). At each
horizon compare the probability of ending one unit from zero to the probability of ending
at zero. One arbitrary real floor and one unknown positive gain distort all these ratios.
The first five readings identify $x$, gain and floor. Four already do unless
$3v=3u-1$ and $6u^2=1$. At that admissible resonance *any* two positive tilts can agree
through horizon four with suitable gain and floor. The registers below keep the first
reading and the next differences from it multiplied by the known zero-endpoint weights
in units of the all-hold path. No direction tag or unconditioned drift is supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent coordinates in a finite
product. The unsigned walk leakage calibration is derived here. -/
theorem unsigned_bridge_leakage_resonance (u v : ℝ) (pu : 0 < u) (pv : 0 < v) :
    let A := fun x g : ℝ => g*(x+u/x)
    let B := fun x g : ℝ => g*v/x
    let d := fun a b x g : ℝ => a*A x g+b*B x g
    let first := fun x g f : ℝ => (f+A x g,d (1-2*u) 2 x g,
      d (2-3*u-3*v) 6 x g,d (3-8*v-6*u^2) (12+8*u) x g)
    let last := d (4+10*u-10*v-20*u^2-20*u*v) (20+40*u+10*v)
    (∀ x g f X G F : ℝ,0<x → 0<g → 0<X → 0<G → first x g f=first X G F →
      (last x g=last X G ∨ ¬(3*v=3*u-1 ∧ 6*u^2=1)) → x=X ∧ g=G ∧ f=F) ∧
      (3*v=3*u-1 → 6*u^2=1 → ∀ x g f X : ℝ,0<x → 0<g → 0<X →
        ∃ G>0,∃ F,first x g f=first X G F) := by
  intro A B d first last
  let a := 1-2*u; let b := 2-3*u-3*v; let c := 3-8*v-6*u^2
  let e := 12+8*u; let l := 4+10*u-10*v-20*u^2-20*u*v; let m := 20+40*u+10*v
  have recover x g X G (px : 0<x) (pg : 0<g) (pX : 0<X)
      (s : A x g=A X G) (t : B x g=B X G) : x=X ∧ g=G := by
    have ident y k (py : 0<y) : A y k*v=B y k*(y^2+u) := by
      dsimp only [A,B]; field_simp [py.ne']
    have h := ident X G pX; rw [←s,←t,ident x g px] at h
    have pos : 0<B x g := div_pos (mul_pos pg pv) px
    have sq := mul_left_cancel₀ pos.ne' h
    have xx : x=X := by nlinarith only [sq,px,pX]
    rw [←xx] at t; dsimp only [B] at t
    exact ⟨xx,mul_right_cancel₀ pv.ne' ((div_left_inj₀ px.ne').mp t)⟩
  constructor
  · intro x g f X G F px pg pX _ eq more
    dsimp only [first] at eq; simp only [Prod.mk.injEq] at eq; obtain ⟨floor,h2,h3,h4⟩ := eq
    let s := A x g-A X G; let t := B x g-B X G
    have row (q r : ℝ) (h : d q r x g=d q r X G) : q*s+r*t=0 := by
      dsimp only [s,t,d] at *; linear_combination h
    have z2 := row a 2 h2; have z3 := row b 6 h3; have z4 := row c e h4
    have det q r (z : q*s+r*t=0) : (a*r-2*q)*s=0 := by linear_combination r*z2-2*z
    have zero : s=0 := by
      by_contra ne; have d3 := (mul_eq_zero.mp (det _ _ z3)).resolve_right ne
      have d4 := (mul_eq_zero.mp (det _ _ z4)).resolve_right ne
      dsimp only [a,b,c,e] at d3 d4
      have h : 3*v=3*u-1 := by linarith only [d3]
      have k : 6*u^2=1 := by nlinarith only [d4,h]
      rcases more with yes|no
      · have d5 := (mul_eq_zero.mp (det l m (row l m yes))).resolve_right ne
        dsimp only [a,l,m] at d5
        have eq : 10*u=4 := by linear_combination 3*d5-(30+20*u)*h+10*k
        nlinarith only [eq,k,congrArg (· * u) eq]
      · exact no ⟨h,k⟩
    have zero' : t=0 := by rw [zero,mul_zero,zero_add] at z2; linarith only [z2]
    have names := recover x g X G px pg pX (sub_eq_zero.mp zero) (sub_eq_zero.mp zero')
    exact ⟨names.1,names.2,by linarith only [floor,sub_eq_zero.mp zero]⟩
  · intro h k x g f X px pg pX
    have a0 : 0<a := by
      dsimp only [a]; by_contra! neg
      nlinarith only [k,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2)
        (show 1/2≤u by linarith only [neg])]
    have positive y (py : 0<y) : 0<d a 2 y 1 := by dsimp only [d,A,B]; positivity
    let G := g*(d a 2 x 1)/(d a 2 X 1)
    have pG : 0<G := div_pos (mul_pos pg (positive x px)) (positive X pX)
    have factor i j y w : d i j y w=w*d i j y 1 := by dsimp only [d,A,B]; ring
    have eq2 : d a 2 X G=d a 2 x g := by
      rw [factor _ _ X,factor _ _ x]; exact div_mul_cancel₀ _ (positive X pX).ne'
    have rows i j (de : a*j=2*i) : d i j X G=d i j x g := by
      dsimp only [d] at *; linear_combination (j/2)*eq2-((A X G-A x g)/2)*de
    refine ⟨G,pG,f+A x g-A X G,?_⟩
    dsimp only [first]; simp only [Prod.mk.injEq]
    exact ⟨by ring,eq2.symm,(rows b 6 (by dsimp only [a,b]; linarith only [h])).symm,
      (rows c e (by dsimp only [a,c,e]; nlinarith only [h,k])).symm⟩

end MathlibExt.Probability
