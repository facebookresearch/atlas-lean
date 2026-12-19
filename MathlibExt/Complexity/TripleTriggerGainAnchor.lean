/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Real Set

private theorem laguerreStep (P : ℝ[X]) (a z : ℝ) :
    let Q := (1-C a*X)*P
    Q.derivative.eval z^2-Q.eval z*Q.derivative.derivative.eval z=
      (1-a*z)^2*(P.derivative.eval z^2-P.eval z*P.derivative.derivative.eval z)+a^2*P.eval z^2 := by
  intro Q; simp [Q,derivative_mul]; ring

private theorem curvature (L : List ℝ) (z : ℝ) :
    let F := (L.map (fun a => (1:ℝ[X])-C a*X)).prod
    0≤F.derivative.eval z^2-F.eval z*F.derivative.derivative.eval z := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.prod_cons]; rw [laguerreStep]
    exact add_nonneg (mul_nonneg (sq_nonneg _) ih) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **Three equal trigger rates self-calibrate a hit detector; two equal pairs need not.**
For a gain $g$ and a real polynomial $p$, the reading at $x$ is $g(1-p(x))$. A panel of
rates $c_1,\dots,c_m$ has no-hit polynomial $\prod_i(1-c_iX)$; the factor $1-cx$ reads as the
probability that a sensor of rate $c$ does not trigger at throttle $x$ only when $0\le cx\le 1$.

First, let $P$ be a real polynomial, let $a,b,g,G>0$, and let $c_1,\dots,c_m$ ($m\ge 0$) be
arbitrary real numbers. Put $A=(1-aX)^3P$ and $B=(1-bX)\prod_i(1-c_iX)$. If
$g(1-A(x))=G(1-B(x))$ for all $0<x<1$, then $g=G$ and $A=B$.

Second, let $0<e<1$, and put $u=\sqrt{1+e}$, $v=\sqrt{1-e}$, $x=4-u$, $y=4-v$, $z=4+v$,
$h=4+u$ and $G=(1-e^2/225)/2$. Then $1<x<y<z<h$, so the rates $1/x,1/y,1/z,1/h$ are distinct
and lie in $(0,1)$. Moreover $0<G<1/2$, and for every real $t$,
$\frac12\bigl(1-(1-t/3)^2(1-t/5)^2\bigr)=G\bigl(1-(1-t/x)(1-t/y)(1-t/z)(1-t/h)\bigr)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent trigger draws at each
throttle. The gain anchor and the continuous two-pair ambiguity are proved here. -/
theorem triple_trigger_gain_anchor :
    let F := fun L : List ℝ => (L.map (fun a => (1:ℝ[X])-C a*X)).prod
    let read := fun (g : ℝ) (p : ℝ[X]) x => g*(1-p.eval x)
    (∀ (P : ℝ[X]) (a g G : ℝ) (b : ℝ) (L : List ℝ),0<a → 0<g → 0<G → 0<b →
      let A := (1-C a*X)^3*P; let B := F (b::L)
      (∀ x∈Ioo (0:ℝ) 1,read g A x=read G B x) → g=G ∧ A=B) ∧
      ∀ e∈Ioo (0:ℝ) 1,let u := sqrt (1+e); let v := sqrt (1-e)
        let x := 4-u; let y := 4-v; let z := 4+v; let h := 4+u
        let G := (1-e^2/225)/2
        1<x ∧ x<y ∧ y<z ∧ z<h ∧ 0<G ∧ G<1/2 ∧
          ∀ t : ℝ,read (1/2) (F [1/3,1/3,1/5,1/5]) t=read G (F [1/x,1/y,1/z,1/h]) t := by
  intro F read; constructor
  · intro P a g G b L pa pg pG pb A B obs
    have poly : C g*(1-A)=C G*(1-B) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Ioo_infinite (by norm_num : (0:ℝ)<1)).mono; intro t ht
      simpa [read] using obs t ht
    let t := 1/a
    have van : A.eval t=0 ∧ A.derivative.eval t=0 ∧ A.derivative.derivative.eval t=0 := by
      dsimp only [A]; simp [derivative_mul,derivative_pow,t,pa.ne']
    have p1 := congrArg Polynomial.derivative poly
    have p2 := congrArg Polynomial.derivative p1
    have h1 := congrArg (fun Q : ℝ[X] => Q.eval t) p1
    have h2 := congrArg (fun Q : ℝ[X] => Q.eval t) p2
    have first : G=0 ∨ B.derivative.eval t=0 := by simpa [derivative_mul,van.2.1] using h1
    have second : G=0 ∨ B.derivative.derivative.eval t=0 := by
      simpa [derivative_mul,van.2.2] using h2
    have root : B.eval t=0 := by
      by_contra ne
      let U := F L; have prod : B.eval t=(1-b*t)*U.eval t := by simp [B,F,U]
      have un : U.eval t≠0 := fun h => ne (by rw [prod,h,mul_zero])
      have id := laguerreStep U b t
      change B.derivative.eval t^2-B.eval t*B.derivative.derivative.eval t=_ at id
      have v1 : B.derivative.eval t=0 := first.resolve_left pG.ne'
      have v2 : B.derivative.derivative.eval t=0 := second.resolve_left pG.ne'
      rw [v1,v2] at id
      nlinarith only [id,mul_nonneg (sq_nonneg (1-b*t)) (curvature L t),
        mul_pos (sq_pos_of_pos pb) (sq_pos_of_ne_zero un)]
    have eq : g=G := by simpa [van.1,root] using congrArg (fun Q : ℝ[X] => Q.eval t) poly
    refine ⟨eq,?_⟩; rw [←eq] at poly
    have c : C g≠(0:ℝ[X]) := by simpa using pg.ne'
    exact sub_right_injective (mul_left_cancel₀ c poly)
  · intro e box u v x y z h G
    have plus : 0<1+e := by linarith [box.1]
    have neg : 0<1-e := sub_pos.mpr box.2
    have su : u^2=1+e := sq_sqrt plus.le; have sv : v^2=1-e := sq_sqrt neg.le
    have pv : 0<v := sqrt_pos.mpr neg
    have uv : v<u := sqrt_lt_sqrt neg.le (by linarith [box.1])
    have u3 : u<3 := by nlinarith only [su,box.2,sq_nonneg (u-3)]
    have px : 1<x := by dsimp only [x]; linarith
    have xy : x<y := by dsimp only [x,y]; linarith
    have yz : y<z := by dsimp only [y,z]; linarith
    have zh : z<h := by dsimp only [z,h]; linarith
    have e2 : e^2<1 := by nlinarith only [mul_pos neg plus]
    refine ⟨px,xy,yz,zh,by dsimp only [G]; linarith,
      by dsimp only [G]; nlinarith only [sq_pos_of_pos box.1],?_⟩
    intro t; have xn : x≠0 := by linarith
    have yn : y≠0 := by linarith
    have zn : z≠0 := by linarith
    have hn : h≠0 := by linarith
    have normal : x*y*z*h=225-e^2 := by
      dsimp only [x,y,z,h]; linear_combination (v^2-16)*su+(1+e-16)*sv
    have raw : (x-t)*(h-t)*(y-t)*(z-t)=((3-t)*(5-t))^2-e^2 := by
      dsimp only [x,y,z,h]; linear_combination (v^2-(4-t)^2)*su+(1+e-(4-t)^2)*sv
    simp only [read,F,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      eval_mul,eval_sub,eval_one,eval_C,eval_X,mul_one,G]
    have old : (1-1/3*t)*(1-1/3*t)*(1-1/5*t)*(1-1/5*t)=((3-t)*(5-t))^2/225 := by ring
    have other : (1-1/x*t)*(1-1/y*t)*(1-1/z*t)*(1-1/h*t)=
        ((x-t)*(h-t)*(y-t)*(z-t))/(x*y*z*h) := by field_simp
    simp only [←mul_assoc]; rw [old,other,raw,normal]
    have d : 225-e^2≠0 := by linarith
    field_simp; ring

end MathlibExt.Probability
