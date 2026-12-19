/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def form (s : Fin 3 → ℝ) (x y : ℝ) := x^2*s 0+y^2*s 1+x*y*(s 2-s 0-s 1)

private theorem midpointForm (m : Fin 3 → ℝ) (pm : ∀ i, 0 < m i) (one : (∑ i, m i) = 1)
    (x y : ℝ) (live : x ≠ 0 ∨ y ≠ 0) : 0<form (fun i => (1-m i)^2) x y := by
  have sum := one; rw [Fin.sum_univ_three] at sum
  let a := 1-m 0; let b := 1-m 1; let c := 1-m 2; let h := c^2-a^2-b^2
  have d : 4*a^2*b^2-h^2=16*m 0*m 1*m 2 := by
    have m2 : m 2=1-m 0-m 1 := by linarith only [sum]
    dsimp only [a,b,c,h]; rw [m2]; ring
  have pa : 0<a := by dsimp only [a]; linarith only [sum,pm 1,pm 2]
  change 0<x^2*a^2+y^2*b^2+x*y*h
  by_cases zero : y=0
  · rw [zero]; have nz := live.resolve_right (not_not.mpr zero)
    nlinarith only [mul_pos (sq_pos_of_ne_zero nz) (sq_pos_of_pos pa)]
  have plus := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<16) (pm 0)) (pm 1)) (pm 2))
    (sq_pos_of_ne_zero zero)
  apply pos_of_mul_pos_right (a:=4*a^2) _ (by positivity)
  have det := congrArg (fun t : ℝ => t*y^2) d
  nlinarith only [sq_nonneg (2*a^2*x+h*y),plus,det]

private theorem squareForm (z : Fin 3 → ℝ) (sum : (∑ i, z i) = 0) (x y : ℝ) :
    form (fun i => (z i)^2) x y=(x*z 0+y*z 1)^2 := by
  rw [Fin.sum_univ_three] at sum; have e : z 2= -z 0-z 1 := by linarith only [sum]
  dsimp only [form]; rw [e]; ring

/-- **Two anonymous primary vetoes identify both three-name laws despite two lost pass rates.**
A reserve proposes one of three names with a known strictly positive law. In the first arm
one of two primaries, chosen fairly, vetoes its own draw. In the second arm both primaries
make independent draws and either may veto. Observe the normalized histogram of the reserve
name in each passing cohort, not the identity of a veto or either pass fraction. These two
histograms recover both primary laws up to a single global interchange. Write $m$ for their
midpoint and $z$ for half their difference; the first has positive entries summing to one
and the second sums to zero. Algebraically no bound on the signed differences is needed.
After division by the known proposal masses each histogram is known only up to its own
positive multiplier. On four names even exact unnormalized readings can hide a nonglobal swap.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product draws. The
two anonymous-veto reconstruction is derived here. -/
theorem three_name_anonymous_primary_veto (m M z Z : Fin 3 → ℝ)
    (mid : (∑ i, m i) = 1 ∧ (∑ i, M i) = 1) (positive : ∀ i, 0 < m i ∧ 0 < M i)
    (bal : (∑ i, z i) = 0 ∧ (∑ i, Z i) = 0) :
    let both := fun (m z : Fin 3 → ℝ) i => (1-m i+z i)*(1-m i-z i)
    ((∃ a>0,∀ i,1-m i=a*(1-M i)) ∧ (∃ b>0,∀ i,both m z i=b*both M Z i)) ↔
      m=M ∧ (z=Z ∨ z=fun i => -Z i) := by
  intro both; constructor
  · rintro ⟨⟨a,_,f⟩,b,pb,g⟩
    have sa := sum_congr (s₁:=univ) rfl (fun i _ => f i)
    rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,mid.1,mid.2] at sa
    norm_num at sa; have a1 : a=1 := by linarith only [sa]
    have mm : m=M := by
      funext i; have h := f i; rw [a1,one_mul] at h; linarith only [h]
    subst M; let B := fun i => (1-m i)^2
    have row i : B i-(z i)^2=b*(B i-(Z i)^2) := by
      dsimp only [both] at g; dsimp only [B]; linear_combination g i
    have never (u v : Fin 3 → ℝ) (t : ℝ) (pt : 0<t) (up : t<1)
        (su : (∑ i,u i)=0) (sv : (∑ i,v i)=0) (eq : ∀ i,B i-(u i)^2=t*(B i-(v i)^2)) : False := by
      obtain ⟨x,y,live,zero⟩ : ∃ x y : ℝ,(x≠0 ∨ y≠0) ∧ x*u 0+y*u 1=0 := by
        by_cases a : u 0=0
        · exact ⟨1,0,Or.inl one_ne_zero,by rw [a]; ring⟩
        · exact ⟨u 1,-u 0,Or.inr (neg_ne_zero.mpr a),by ring⟩
      have identity : form (fun i => (u i)^2) x y=
          (1-t)*form B x y+t*form (fun i => (v i)^2) x y := by
        dsimp only [form]; linear_combination -(x^2-x*y)*(eq 0)-(y^2-x*y)*(eq 1)-x*y*(eq 2)
      rw [squareForm _ su,squareForm _ sv,zero,zero_pow (by decide)] at identity
      have p := mul_pos (sub_pos.mpr up) (midpointForm m (fun i => (positive i).1) mid.1 x y live)
      have q := mul_nonneg pt.le (sq_nonneg (x*v 0+y*v 1)); change 0<(1-t)*form B x y at p
      linarith only [p,q,identity]
    have b1 : b=1 := by
      rcases lt_trichotomy b 1 with l|e|l
      · exact (never z Z b pb l bal.1 bal.2 row).elim
      · exact e
      · apply False.elim
        apply never Z z (1/b) (one_div_pos.mpr pb) ((div_lt_one pb).mpr l) bal.2 bal.1
        intro i; rw [row]; field_simp [pb.ne']
    have eq i : (z i)^2=(Z i)^2 := by have h := row i; rw [b1,one_mul] at h; linarith only [h]
    have u := bal.1; have v := bal.2; rw [Fin.sum_univ_three] at u v
    have z2 : z 2= -z 0-z 1 := by linarith only [u]
    have Z2 : Z 2= -Z 0-Z 1 := by linarith only [v]
    have e := eq 2; rw [z2,Z2] at e
    have cross : z 0*z 1=Z 0*Z 1 := by linear_combination (e-eq 0-eq 1)/2
    have whole (f g : Fin 3 → ℝ) (h0 : f 0=g 0) (h1 : f 1=g 1)
        (h2 : f 2= -f 0-f 1) (g2 : g 2= -g 0-g 1) : f=g := by
      funext i; fin_cases i
      · exact h0
      · exact h1
      · change f 2=g 2; rw [h2,g2,h0,h1]
    refine ⟨rfl,?_⟩; have n2 : -Z 2= -(-Z 0)-(-Z 1) := by rw [Z2]; ring
    by_cases zero : Z 0=0
    · have h0 : z 0=0 := by have e := eq 0; rw [zero] at e; nlinarith only [e]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq 1) with l|l
      · exact Or.inl (whole z Z (h0.trans zero.symm) l z2 Z2)
      · exact Or.inr (whole z (fun i => -Z i) (by rw [h0,zero,neg_zero]) l z2 n2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq 0) with l|l <;> rw [l] at cross
    · exact Or.inl (whole z Z l (mul_left_cancel₀ zero cross) z2 Z2)
    · exact Or.inr (whole z (fun i => -Z i) l
        (by apply mul_left_cancel₀ zero; linear_combination -cross) z2 n2)
  · rintro ⟨rfl,rfl|h⟩
    · exact ⟨⟨1,zero_lt_one,fun i => (one_mul _).symm⟩,1,zero_lt_one,fun i => (one_mul _).symm⟩
    · exact ⟨⟨1,zero_lt_one,fun i => (one_mul _).symm⟩,1,zero_lt_one,fun i => by
        dsimp only [both]; rw [h]; ring⟩

end MathlibExt.Probability
