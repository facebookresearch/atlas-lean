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

/-- **Weighted triangle price of inconsistent pairwise log odds.**
For a finite table of antisymmetric pair scores (for example, pairwise log odds)
choose labels independently with positive masses of total one. Fit score $a_{ij}$ by
$r_i-r_j$ in weighted squared error. The unique mean-zero optimal ratings are the
weighted row means. The minimum error equals one third the expected squared cyclic
sum around three independent labels. Departing from an optimal rating increases
error by exactly twice the variance of the change in ratings; the only ambiguity
without centering is addition of a common constant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, defines inner products on positive finite
probability spaces. The weighted triangle identity and least-squares correction of pairwise log
odds are proved here. -/
theorem triangle_log_odds_residual {I : Type*} [Fintype I] (p : I → ℝ) (a : I → I → ℝ)
    (pos : ∀ i, 0 < p i) (unit : (∑ i, p i) = 1) (anti : ∀ i j, a i j = -a j i) :
    let E := fun f : I → ℝ => ∑ i,p i*f i
    let s := fun i => E (a i)
    let R := fun r : I → ℝ => E (fun i => E (fun j => (a i j-r i+r j)^2))
    let V := fun v : I → ℝ => E (fun i => (v i-E v)^2)
    let tri := E (fun i => E (fun j => E (fun k => (a i j+a j k+a k i)^2)))
    E s=0 ∧ 3*R s=tri ∧ (∀ r,R r-R s=2*V (fun i => r i-s i)) ∧
      ∀ r,E r=0 → R s≤R r ∧ (R r=R s ↔ r=s) := by
  intro E s R V tri
  have lin (f g : I → ℝ) u v : E (fun i => u*f i+v*g i)=u*E f+v*E g := by
    dsimp only [E]
    simp_rw [mul_add,sum_add_distrib,mul_left_comm (p _) u,mul_left_comm (p _) v,←mul_sum]
  have eqv (f g : I → ℝ) (eq : ∀ i,f i=g i) : E f=E g := congrArg E (funext eq)
  have con (u : ℝ) : E (fun _ => u)=u := by dsimp only [E]; rw [←sum_mul,unit,one_mul]
  have sm (f : I → ℝ) u : E (fun i => u*f i)=u*E f := by
    dsimp only [E]; simp_rw [mul_left_comm (p _) u,←mul_sum]
  have add (f g : I → ℝ) : E (fun i => f i+g i)=E f+E g := by simpa using lin f g 1 1
  have sub (f g : I → ℝ) : E (fun i => f i-g i)=E f-E g := by
    simpa [sub_eq_add_neg] using lin f g 1 (-1)
  have comm (f : I → I → ℝ) : E (fun i => E (f i))=E (fun j => E (fun i => f i j)) := by
    dsimp only [E]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _; ring
  have col j : E (fun i => a i j)= -s j := by
    have h := eqv _ _ (fun i => show a i j= (-1)*a j i by rw [neg_one_mul,anti i j])
    rw [h,sm]; ring
  have zero : E s=0 := by
    have h := comm a; change E s=_ at h; simp_rw [col] at h
    have n := sm s (-1); simp only [neg_one_mul] at n; linarith only [h,n]
  let b := fun i j => a i j-s i+s j
  have row i : E (b i)=0 := by dsimp only [b]; rw [add,sub,con,zero]; change s i-s i+0=0; ring
  have bc j : E (fun i => b i j)=0 := by dsimp only [b]; rw [add,sub,col,zero,con]; ring
  let W := fun f : I → I → ℝ => E (fun i => E (f i))
  let J := fun f : I → I → I → ℝ => E (fun i => E (fun j => E (f i j)))
  have wa f g : W (fun i j => f i j+g i j)=W f+W g := by dsimp only [W]; simp_rw [add]
  have wm f (u : ℝ) : W (fun i j => u*f i j)=u*W f := by dsimp only [W]; simp_rw [sm]
  have ja f g : J (fun i j k => f i j k+g i j k)=J f+J g := by dsimp only [J]; simp_rw [add]
  have jm f (u : ℝ) : J (fun i j k => u*f i j k)=u*J f := by dsimp only [J]; simp_rw [sm]
  have rot f : J f=J (fun i j k => f j k i) := by
    dsimp only [J]
    calc
      _ = E (fun a => E (fun k => E (fun j => f a j k))) := eqv _ _ (fun a => comm (f a))
      _ = _ := comm _
  let q := fun i j k => b i j*b j k
  have q0 : J q=0 := by dsimp only [J,q]; simp_rw [sm,row,mul_zero,con]
  have triEq : tri=3*R s := by
    let d := fun i j (_ : I) => (b i j)^2
    have d0 : J d=R s := by dsimp only [J,d]; simp_rw [con]; rfl
    have point i j k : (a i j+a j k+a k i)^2=d i j k+d j k i+d k i j+
        2*(q i j k+q j k i+q k i j) := by dsimp only [d,q,b]; ring
    have r1 f := (rot f).symm
    have r2 (f : I → I → I → ℝ) : J (fun i j k => f k i j)=J f :=
      (rot (fun i j k => f j k i)).symm.trans (rot f).symm
    change J _=_; simp_rw [point,ja,jm]; simp only [ja,r2 d,r2 q,r1 d,r1 q,d0,q0]; ring
  have gap r : R r-R s=2*V (fun i => r i-s i) := by
    let v := fun i => r i-s i
    have e1 : W (fun i j => v i*b i j)=0 := by dsimp only [W]; simp_rw [sm,row,mul_zero,con]
    have e2 : W (fun i j => v j*b i j)=0 := by
      dsimp only [W]; rw [comm]; simp_rw [sm,bc,mul_zero,con]
    have circ : W (fun i j => v i*v j)=(E v)^2 := by
      dsimp only [W]; simp_rw [sm, mul_comm _ (E v), sm]; ring
    have vv : V v=E (fun i => (v i)^2)-(E v)^2 := by
      have ex i : (v i-E v)^2=(v i)^2+(-2*E v)*v i+(E v)^2 := by ring
      dsimp only [V]; simp_rw [ex,add,con,sm]; ring
    have pp i j : (a i j-r i+r j)^2=(b i j)^2+((v i)^2+(v j)^2)+
        (-2)*(v i*v j)+(-2)*(v i*b i j)+2*(v j*b i j) := by dsimp only [b,v]; ring
    change W _-W (fun i j => (b i j)^2)=2*V v; simp_rw [pp,wa,wm,circ,e1,e2,vv]
    dsimp only [W]; simp_rw [con]; ring
  refine ⟨zero,triEq.symm,gap,?_⟩; intro r centered
  let v := fun i => r i-s i; have ev : E v=0 := by dsimp only [v]; rw [sub,centered,zero,sub_self]
  have e := gap r; change _=2*V v at e; dsimp only [V] at e; rw [ev] at e; simp only [sub_zero] at e
  have nn i := mul_nonneg (pos i).le (sq_nonneg (v i))
  have ge := sum_nonneg (s := univ) (fun i _ => nn i)
  refine ⟨by linarith only [e,ge],⟨?_,fun h => h ▸ rfl⟩⟩; intro h; rw [h,sub_self] at e
  have z : E (fun i => (v i)^2)=0 := by linarith only [e]
  funext i; have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp z i (mem_univ i)
  have zz := (mul_eq_zero.mp eq).resolve_left (pos i).ne'
  exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zz)

end MathlibExt.Probability
