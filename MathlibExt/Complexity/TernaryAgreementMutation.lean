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

/-- **Uniform mutation creates a fold in the stationary ternary pair-agreement law.**
Retaining equal iid pairs squares the three positive masses before normalization. Mix in a
uniform redraw with probability $e$. A nonuniform fixed point must have one exceptional
mass and two equal masses. The ratio $r$ of exceptional to ordinary mass satisfies
$e(r+1)(r+2)=3r$. In particular mutation rates strictly between $1/2$ and the fold
$3/(3+2\sqrt2)$ have two different stationary shapes, both with one large mass.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about collisions of independent draws on
the cube. The equilibrium shapes of matching-pair selection followed by uniform mutation are
proved here. -/
theorem ternary_agreement_mutation (a b c e : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (mass : a + b + c = 1) (pe : e ∈ Ioo (0 : ℝ) 1) :
    let S := a^2+b^2+c^2; let f := fun x => e/3+(1-e)*x^2/S
    let good := fun x y : ℝ => e*(x/y+1)*(x/y+2)=3*(x/y)
    ((f a=a ∧ f b=b ∧ f c=c) ↔ (a=b ∧ b=c) ∨
      (b=c ∧ good a b) ∨ (a=c ∧ good b a) ∨ (a=b ∧ good c a)) ∧
      (1/2<e → e<3/(3+2*sqrt 2) → ∃ r s : ℝ,1<r ∧ r<s ∧
        ∀ t : ℝ, e*(t+1)*(t+2)=3*t ↔ t=r ∨ t=s) ∧
      (3/(3+2*sqrt 2)<e → a≠b ∨ b≠c → ¬(f a=a ∧ f b=b ∧ f c=c)) := by
  intro S f good; have nz : 0<S := by dsimp [S]; positivity
  have diff x y (p : f x=x) (q : f y=y) : x=y ∨ (1-e)*(x+y)=S := by
    dsimp only [f] at p q; field_simp [nz.ne'] at p q
    have z : (x-y)*((1-e)*(x+y)-S)=0 := by linear_combination (p-q)/3
    rcases mul_eq_zero.mp z with l|l <;>
      first | exact Or.inl (sub_eq_zero.mp l) | exact Or.inr (sub_eq_zero.mp l)
  have rep x y (py : 0<y) (s : x+y+y=1) (ss : S=x^2+y^2+y^2) :
      (f x=x ∧ f y=y) ↔ x=y ∨ good x y := by
    dsimp only [f,good]; constructor
    · rintro ⟨u,v⟩; field_simp [nz.ne'] at u v
      have r : (x-y)*(e*(x+y)*(x+2*y)-3*x*y)=0 := by
        rw [ss] at u v; linear_combination x*v-y*u
      rcases mul_eq_zero.mp r with g|g; · exact Or.inl (sub_eq_zero.mp g)
      right; field_simp [py.ne']; linear_combination g
    · rintro (rfl|z)
      · rw [ss] at nz ⊢; have h : x=1/3 := by linarith only [s]
        rw [h]; constructor <;> ring
      · field_simp [py.ne'] at z
        have E : e*(x+y)=3*x*y := by linear_combination z-e*(x+y)*s
        rw [ss] at nz ⊢; constructor <;> field_simp [nz.ne']
        · linear_combination -2*(x-y)*E-3*x^2*s
        · linear_combination (x-y)*E-3*y^2*s
  have classify : (f a=a ∧ f b=b ∧ f c=c) ↔ (a=b ∧ b=c) ∨
      (b=c ∧ good a b) ∨ (a=c ∧ good b a) ∨ (a=b ∧ good c a) := by
    constructor
    · rintro ⟨x,y,z⟩; rcases diff a b x y with h|h
      · subst b
        rcases (rep c a pa (by linarith only [mass]) (by dsimp [S]; ring)).mp ⟨z,x⟩ with q|q <;>
          tauto
      rcases diff b c y z with k|k
      · subst c; rcases (rep a b pb mass (by rfl)).mp ⟨x,y⟩ with q|q <;>
          tauto
      have ac : a=c := by apply mul_left_cancel₀ (sub_pos.mpr pe.2).ne'; linear_combination h-k
      subst c
      rcases (rep b a pa (by linarith only [mass]) (by dsimp [S]; ring)).mp ⟨y,x⟩ with q|q <;>
          tauto
    · rintro (⟨ab,bc⟩|⟨bc,g⟩|⟨ac,g⟩|⟨ab,g⟩)
      · subst b; subst c; have h := (rep a a pa mass (by rfl)).mpr (Or.inl rfl); tauto
      · subst c; obtain ⟨x,y⟩ := (rep a b pb mass (by rfl)).mpr (Or.inr g); tauto
      · subst c
        obtain ⟨y,x⟩ := (rep b a pa (by linarith only [mass]) (by dsimp [S]; ring)).mpr (Or.inr g)
        tauto
      · subst b
        obtain ⟨z,x⟩ := (rep c a pa (by linarith only [mass]) (by dsimp [S]; ring)).mpr (Or.inr g)
        tauto
  have sq := sq_sqrt (by norm_num : (0:ℝ)≤2); have pos := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  refine ⟨classify,?_,?_⟩
  · intro half cap; let h := 3*(1-e)/(2*e)
    have cen : 2*e*h=3*(1-e) := by dsimp [h]; field_simp [pe.1.ne']
    have gap : sqrt 2<h := (lt_div_iff₀ (by have := pe.1; positivity)).mpr (by
      have l := (lt_div_iff₀ (by positivity)).mp cap; linarith only [l])
    let g := sqrt (h^2-2); have rad : 0<h^2-2 := by
      nlinarith only [mul_pos (sub_pos.mpr gap) (add_pos (pos.trans gap) pos),sq]
    have gg := sq_sqrt rad.le; have pg := sqrt_pos.mpr rad
    have h1 : 1<h := by nlinarith only [gap,sq,pos]
    have lo : 1<h-g := by
      by_contra! bad
      have z := mul_nonneg (sub_nonneg.mpr bad) (show 0≤g+h-1 by linarith only [pg,h1])
      nlinarith only [gg,z,cen,half]
    refine ⟨h-g,h+g,lo,by linarith only [pg],fun t => ?_⟩
    have poly : e*(t+1)*(t+2)-3*t=e*(t-(h-g))*(t-(h+g)) := by linear_combination t*cen+e*gg
    rw [←sub_eq_zero,poly,mul_eq_zero,mul_eq_zero,or_iff_right pe.1.ne',sub_eq_zero,sub_eq_zero]
  · intro cap ne fix; have le (r : ℝ) (pr : 0<r) (z : e*(r+1)*(r+2)=3*r) : False := by
      have h := (div_lt_iff₀ (by positivity)).mp cap
      nlinarith only [mul_nonneg pe.1.le (sq_nonneg (r-sqrt 2)),mul_pos pr (sub_pos.mpr h),z,sq,
        show e*(sqrt 2)^2=e*2 by rw [sq]]
    rcases classify.mp fix with h|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · tauto
    · exact le _ (div_pos pa pb) k
    · exact le _ (div_pos pb pa) k
    · exact le _ (div_pos pc pa) k

end MathlibExt.Probability
