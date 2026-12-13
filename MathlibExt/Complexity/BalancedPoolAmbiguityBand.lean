/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real

/-- **Balanced two-site audits of four ranked names have a sharp ambiguity band.**
Send each side of any two-against-two split of four names to a different site. Repeated
independent draws record whether all names go to one site, but not which site. Represent
ranked masses in the three split coordinates $x,y,z$: the excesses of the side containing
the first name over the opposite side, with partners two, three and four respectively.
Here $x\ge y\ge |z|$ with nonnegative reconstructed masses. The two-draw audits determine
$x,y,|z|$, so only the sign of the last contrast can be hidden, even using every depth.
For distinct compatible rivals at total variation at least $d>0$, and fixed sum $q$ of
squared split contrasts, feasibility is exactly $3d^2\le q\le(1-2d)^2+2d^2$ with
$d\le1/3$. In fact distance exactly $d$ suffices. At the largest distance both bounds
coincide.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws. The hidden
orientation and the sharp ambiguity band are proved here. -/
theorem balanced_pool_ambiguity_band :
    let law := fun (x y z : ℝ) => (![1+x+y+z,1+x-y-z,1-x+y-z,1-x-y+z] : Fin 4 → ℝ)
    let ok := fun x y z => |z|≤y ∧ y≤x ∧ ∀ i,0≤law x y z i
    let site := fun (c : ℝ) (n : ℕ) => ((1+c)/2)^n+((1-c)/2)^n
    let read := fun x y z n => (site x n,site y n,site z n)
    let dist := fun x y z X Y Z => (∑ i : Fin 4,|law x y z i-law X Y Z i|)/8
    (∀ x y z X Y Z,ok x y z → ok X Y Z →
      (read x y z 2=read X Y Z 2 ↔ x=X ∧ y=Y ∧ (z=Z ∨ z= -Z)) ∧
      (read x y z 2=read X Y Z 2 → ∀ n,read x y z n=read X Y Z n)) ∧
      ∀ d q : ℝ,0<d → let fit := fun x y z => ok x y z ∧ ok x y (-z) ∧ x^2+y^2+z^2=q
        ((∃ x y z,fit x y z ∧ d≤dist x y z x y (-z)) ↔
          d≤1/3 ∧ 3*d^2≤q ∧ q≤(1-2*d)^2+2*d^2) ∧
        ((∃ x y z,fit x y z ∧ d≤dist x y z x y (-z)) →
          ∃ x y z,fit x y z ∧ d=dist x y z x y (-z)) := by
  classical
  intro law ok site read dist
  have same c C : site c 2=site C 2 ↔ c=C ∨ c= -C := by
    dsimp only [site]; constructor
    · intro e; have h : (c-C)*(c+C)=0 := by linear_combination 2*e
      exact (mul_eq_zero.mp h).imp sub_eq_zero.mp (fun e => by linarith only [e])
    · rintro (rfl|h); · rfl
      rw [h]; ring
  have delta x y z : dist x y z x y (-z)=|z| := by
    dsimp only [dist]; rw [Fin.sum_univ_four]; dsimp [law,Matrix.cons_val_succ,Matrix.cons_val_zero]
    ring_nf
    norm_num [abs_mul]; ring
  constructor
  · intro x y z X Y Z h H
    have y0 := (abs_nonneg z).trans h.1; have x0 := y0.trans h.2.1
    have Y0 := (abs_nonneg Z).trans H.1; have X0 := Y0.trans H.2.1
    have cls : read x y z 2=read X Y Z 2 ↔ x=X ∧ y=Y ∧ (z=Z ∨ z= -Z) := by
      dsimp only [read]; simp only [Prod.mk.injEq,same]; constructor
      · rintro ⟨e,f,g⟩; exact ⟨e.elim id (fun e => by linarith only [x0,X0,e]),
          f.elim id (fun f => by linarith only [y0,Y0,f]),g⟩
      · rintro ⟨rfl,rfl,e⟩; exact ⟨Or.inl rfl,Or.inl rfl,e⟩
    refine ⟨cls,?_⟩
    intro e n; rcases cls.mp e with ⟨rfl,rfl,rfl|h⟩; · rfl
    simp [read,site,h,add_comm,sub_eq_add_neg]
  · intro d q pd fit
    let target := d≤1/3 ∧ 3*d^2≤q ∧ q≤(1-2*d)^2+2*d^2
    have necessity x y z (f : fit x y z) (amount : d≤dist x y z x y (-z)) : target := by
      obtain ⟨h,H,m⟩ := f; rw [delta] at amount
      have a := h.2.2 (3:Fin 4); have A := H.2.2 (3:Fin 4)
      dsimp [law,Matrix.cons_val_succ,Matrix.cons_val_zero] at a A
      let w := |z|; have wy : w≤y := h.1; have yx := h.2.1
      have budget : x+y+w≤1 := by
        dsimp only [w]; rcases le_total 0 z with p|p
        · rw [abs_of_nonneg p]; linarith only [A]
        · rw [abs_of_nonpos p]; linarith only [a]
      have sq : w^2=z^2 := sq_abs z
      have dw : d≤w := amount; have dy := dw.trans wy; have dx := dy.trans yx
      have lower : 3*d^2≤q := by
        nlinarith only [m,sq,pow_le_pow_left₀ pd.le dw 2,
          pow_le_pow_left₀ pd.le dy 2,pow_le_pow_left₀ pd.le dx 2]
      let big := x+(y-d)+(w-d)
      have big0 : 0≤big := by dsimp only [big]; linarith only [dx,dy,dw,pd]
      have lim : big≤1-2*d := by dsimp only [big]; linarith only [budget]
      have pack : x^2+y^2+w^2≤big^2+2*d^2 := by
        dsimp only [big]; nlinarith only [mul_nonneg (sub_nonneg.mpr dy) (sub_nonneg.mpr dx),
          mul_nonneg (sub_nonneg.mpr dw) (sub_nonneg.mpr dx),
          mul_nonneg (sub_nonneg.mpr dy) (sub_nonneg.mpr dw)]
      exact ⟨by linarith only [budget,dx,dy,dw],lower,
        by nlinarith only [m,sq,pack,pow_le_pow_left₀ big0 lim 2]⟩
    have make (h : target) : ∃ x y z,fit x y z ∧ d=dist x y z x y (-z) := by
      let x := √(q-2*d^2); have cap := h.1; have low := h.2.1; have high := h.2.2
      have sq : x^2=q-2*d^2 := Real.sq_sqrt (by nlinarith only [low,sq_nonneg d])
      have xp : 0≤x := Real.sqrt_nonneg _
      have dx : d≤x := by nlinarith only [low,sq,xp,pd]
      have sum : x+2*d≤1 := by nlinarith only [high,sq,xp,cap]
      have laws (z : ℝ) (zz : z=d ∨ z= -d) : ok x d z := by
        rcases zz with rfl|rfl <;> refine ⟨by simp [abs_of_pos pd],dx,?_⟩ <;>
          intro i <;> fin_cases i <;> dsimp [law,Matrix.cons_val_succ,Matrix.cons_val_zero] <;>
          linarith only [sum,dx,pd]
      refine ⟨x,d,d,⟨laws _ (Or.inl rfl),laws _ (Or.inr rfl),by linarith only [sq]⟩,?_⟩
      rw [delta,abs_of_pos pd]
    have reach : (∃ x y z,fit x y z ∧ d≤dist x y z x y (-z)) ↔ target := by
      constructor
      · rintro ⟨x,y,z,f,v⟩; exact necessity x y z f v
      · intro h; obtain ⟨x,y,z,f,v⟩ := make h; exact ⟨x,y,z,f,v.le⟩
    exact ⟨reach,fun e => make (reach.mp e)⟩

end MathlibExt.Probability
