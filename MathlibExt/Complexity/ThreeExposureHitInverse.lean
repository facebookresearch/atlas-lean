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

/-- **Three doubling exposures identify positive-hit rates despite unknown label efficiencies.**
Each of finitely many labels has one-dose no-hit probability $x_i$ strictly between zero and one, so
its hit probability at $k$ independent doses is $1-x_i^k$. Multiply by an unknown positive
reporting weight before normalizing the label histogram separately at each exposure.
If three labels have distinct one-dose probabilities, the histograms for $k=1,2,4$
identify every $x_i$ and leave only a common multiplier on all reporting weights.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. Identification with label-dependent efficiencies in positive-hit histograms at
three exposures is proved here. -/
theorem three_exposure_hit_inverse {I : Type*} [Fintype I] (w v x y : I → ℝ)
    (pw : ∀ l, 0 < w l) (pv : ∀ l, 0 < v l) (hx : ∀ l, x l ∈ Set.Ioo (0 : ℝ) 1)
    (hy : ∀ l, y l ∈ Set.Ioo (0 : ℝ) 1) (i j k : I) (ij : x i < x j) (jk : x j < x k) :
    let W := fun (w x : I → ℝ) (n : ℕ) l => w l*(1-(x l)^n)
    let Z := fun w x n => ∑ l,W w x n l
    let H := fun w x n l => W w x n l/Z w x n
    ((H w x 1=H v y 1 ∧ H w x 2=H v y 2 ∧ H w x 4=H v y 4) ↔
      x=y ∧ ∃ c>0,∀ l,v l=c*w l) := by
  classical
  intro W Z H
  have pos w x (hw : ∀ l,0<w l) (xx : ∀ l,x l∈Set.Ioo (0:ℝ) 1) n (pn : n≠0) l :
      0<W w x n l := mul_pos (hw l) (sub_pos.mpr (pow_lt_one₀ (xx l).1.le (xx l).2 pn))
  have nz w x (hw : ∀ l,0<w l) (xx : ∀ l,x l∈Set.Ioo (0:ℝ) 1) n (pn : n≠0) :
      0<Z w x n := sum_pos (fun l _ => pos w x hw xx n pn l) ⟨i,mem_univ i⟩
  let c := fun n => Z v y n/Z w x n
  have pc n (pn : n≠0) : 0<c n := div_pos (nz _ _ pv hy _ pn) (nz _ _ pw hx _ pn)
  have row n (pn : n≠0) (eq : H w x n=H v y n) l : W v y n l=c n*W w x n l := by
    have z := (div_eq_div_iff (nz _ _ pw hx _ pn).ne' (nz _ _ pv hy _ pn).ne').mp (congrFun eq l)
    dsimp only [c]; field_simp [(nz _ _ pw hx _ pn).ne']; linear_combination -z
  have step w x n l : W w x (2*n) l=W w x n l*(1+(x l)^n) := by
    dsimp only [W]; rw [two_mul,pow_add]; ring
  constructor
  · rintro ⟨o,t,f⟩; let a := c 2/c 1; let b := c 4/c 2
    have ratio n (pn : n≠0) (one : H w x n=H v y n) (two : H w x (2*n)=H v y (2*n)) l :
        1+(y l)^n=(c (2*n)/c n)*(1+(x l)^n) := by
      have z := row _ (mul_ne_zero (by decide) pn) two l; rw [step,step,row n pn one] at z
      field_simp [(pc n pn).ne']
      apply mul_right_cancel₀ (pos _ _ pw hx _ pn l).ne'; linear_combination z
    have first l : 1+y l=a*(1+x l) := by simpa only [pow_one] using ratio 1 (by decide) o t l
    have second l : 1+(y l)^2=b*(1+(x l)^2) := ratio 2 (by decide) t f l
    have pol l : (a^2-b)*(x l)^2+2*a*(a-1)*x l+((a-1)^2+1-b)=0 := by
      have z : y l=a*(1+x l)-1 := by linarith only [first l]
      have u := second l; rw [z] at u; linear_combination u
    have sec l m (ne : x l≠x m) : (a^2-b)*(x l+x m)+2*a*(a-1)=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination pol l-pol m
    have u := sec i j ij.ne; have v' := sec j k jk.ne
    have quad : a^2-b=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr (ij.trans jk).ne); linear_combination u-v'
    rw [quad] at u; have pa : 0<a := div_pos (pc 2 (by decide)) (pc 1 (by decide))
    have one : a=1 := by
      apply sub_eq_zero.mp; apply mul_left_cancel₀ (mul_pos two_pos pa).ne'; linear_combination u
    have xy l : y l=x l := by have z := first l; rw [one,one_mul] at z; linarith only [z]
    refine ⟨(funext xy).symm,c 1,pc _ (by decide),fun l => ?_⟩
    have z := row 1 (by decide) o l; dsimp only [W] at z; rw [xy,pow_one] at z
    apply mul_right_cancel₀ (sub_pos.mpr (hx l).2).ne'; linear_combination z
  · rintro ⟨rfl,u,pu,scale⟩
    have all n (pn : n≠0) : H w x n=H v x n := by
      have cell l : W v x n l=u*W w x n l := by dsimp only [W]; rw [scale]; ring
      have sum : Z v x n=u*Z w x n := by dsimp only [Z]; simp_rw [cell,←mul_sum]
      funext l; dsimp only [H]; rw [cell,sum]; field_simp [pu.ne',(nz _ _ pw hx n pn).ne']
    exact ⟨all _ (by decide),all _ (by decide),all _ (by decide)⟩

end MathlibExt.Probability
