/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **The unique minimax absolute-error rule for two flips has an interior cubic contact.**
With only the count of successes in two iid Bernoulli trials, report an arbitrary real
number at each count. Under absolute error the sharp uniform risk is $a$, determined
by the unique zero $c$ of $1-3c+c^2-c^3$ in $(0,1/2)$. The unique optimal reports are
$a,1/2,1-a$. Their risk reaches $a$ at both endpoints and at $c$ and $1-c$; symmetry
is a conclusion, not a constraint on competing estimates.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, gives the finite product sampling model. The
minimax absolute-error decision for two trials is proved here. -/
theorem two_flip_absolute_minimax :
    let D := fun x : ℝ => 1-3*x+x^2-x^3
    let R := fun (u v w x : ℝ) => (1-x)^2*|u-x|+2*x*(1-x)*|v-x|+x^2*|w-x|
    ∃ c∈Ioo (0:ℝ) (1/2),D c=0 ∧ (∀ z∈Ioo (0:ℝ) (1/2),D z=0 → z=c) ∧
      let a := c*(1-c)^2/(1-c+c^2)
      R a (1/2) (1-a) c=a ∧ R a (1/2) (1-a) (1-c)=a ∧
      (∀ x∈Icc (0:ℝ) 1,R a (1/2) (1-a) x≤a) ∧ ∀ u v w e : ℝ,
        (∀ x∈Icc (0:ℝ) 1,R u v w x≤e) → a≤e ∧ (e=a → u=a ∧ v=1/2 ∧ w=1-a) := by
  intro D R
  have cnt : Continuous D := by dsimp only [D]; fun_prop
  obtain ⟨c,hc,zero⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1/2) cnt.continuousOn
    (show (0:ℝ)∈Icc (D (1/2)) (D 0) by norm_num [D])
  have pos : 0<c := lt_of_le_of_ne hc.1 (by rintro rfl; norm_num [D] at zero)
  have half : c<1/2 := lt_of_le_of_ne hc.2 (by rintro rfl; norm_num [D] at zero)
  refine ⟨c,⟨pos,half⟩,zero,?_,?_⟩
  · intro z hz e; have factor : D z-D c=(c-z)*(3-z-c+z^2+z*c+c^2) := by dsimp only [D]; ring
    rw [e,zero,sub_self] at factor
    have p : 0<3-z-c+z^2+z*c+c^2 := by
      nlinarith only [hz.2,half,sq_nonneg z,sq_nonneg c,mul_pos hz.1 pos]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp factor.symm).resolve_right p.ne')).symm
  · intro a; let d := 1-c+c^2; have pd : 0<d := by dsimp only [d]; nlinarith only [half,sq_nonneg c]
    have id : a*d=c*(1-c)^2 := div_mul_cancel₀ _ pd.ne'
    have pa : 0<a := div_pos (mul_pos pos (sq_pos_of_pos (by linarith only [half]))) pd
    have ac : a<c := (div_lt_iff₀ pd).mpr (by dsimp only [d]; nlinarith only [sq_pos_of_pos pos])
    have der : a*(2*c-1)-1+4*c-3*c^2=0 := by
      apply mul_right_cancel₀ pd.ne'; dsimp only [D] at zero; dsimp only [d] at id ⊢
      linear_combination (2*c-1)*id+(c-1)*zero
    let Q := fun x : ℝ => a*(1-x+x^2)-x*(1-x)^2
    have factor x : Q x=(x-c)^2*(2+a-2*c-x) := by
      dsimp only [Q,d] at *; linear_combination id+(x-c)*der
    have sym x : R a (1/2) (1-a) (1-x)=R a (1/2) (1-a) x := by
      dsimp only [R]; rw [show a-(1-x)= -((1-a)-x) by ring,show 1/2-(1-x)= -(1/2-x) by ring,
        show (1-a)-(1-x)= -(a-x) by ring]; simp only [abs_neg]; ring
    have lowerHalf x (hx : x∈Icc (0:ℝ) (1/2)) :
        R a (1/2) (1-a) x≤a ∧ (x=c → R a (1/2) (1-a) x=a) := by
      dsimp only [R]; rw [abs_of_nonneg (show 0≤1/2-x by linarith only [hx.2]),
        abs_of_nonneg (show 0≤1-a-x by linarith only [hx.2,ac,half])]
      by_cases low : x<a
      · rw [abs_of_nonneg (sub_nonneg.mpr low.le)]; constructor
        · nlinarith only [mul_nonneg pa.le hx.1]
        · rintro rfl; linarith only [ac,low]
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt low))]; have eq := factor x
        have nn : 0≤Q x := eq ▸ mul_nonneg (sq_nonneg _) (by linarith only [pa,half,hx.2])
        refine ⟨?_,?_⟩
        · dsimp only [Q] at nn; nlinarith only [nn]
        · rintro rfl; dsimp only [d] at id; nlinarith only [id]
    have touch := (lowerHalf c hc).2 rfl
    refine ⟨touch,(sym c).trans touch,?_,?_⟩
    · intro x hx; rcases le_or_gt x (1/2) with l|h
      · exact (lowerHalf x ⟨hx.1,l⟩).1
      · rw [←sym]; exact (lowerHalf _ ⟨sub_nonneg.mpr hx.2,by linarith only [h]⟩).1
    · intro u v w e safe; have U := safe 0 (by norm_num); have W := safe 1 (by norm_num)
      simp only [R,sub_zero,sub_self,zero_pow (by decide : 2≠0),one_pow,mul_zero,zero_mul,
        sub_zero,one_mul,zero_add,add_zero] at U W
      have u0 := (le_abs_self u).trans U; have w0 := (neg_le_abs (w-1)).trans W
      have cert x (hx : x∈Icc (0:ℝ) 1) (vsign : ℝ) (hv : vsign≤|v-x|) :
          (1-x)^2*(x-u)+2*x*(1-x)*vsign+x^2*(w-x)≤e := by
        have lo := neg_le_abs (u-x); have hi := le_abs_self (w-x)
        dsimp only [R] at safe; have l := mul_le_mul_of_nonneg_left lo (sq_nonneg (1-x))
        have m := mul_le_mul_of_nonneg_left hv (mul_nonneg (show 0≤2*x by linarith only [hx.1])
          (sub_nonneg.mpr hx.2))
        nlinarith only [safe x hx,l,m,mul_le_mul_of_nonneg_left hi (sq_nonneg x)]
      have h1 := cert c ⟨hc.1,by linarith only [hc.2]⟩ _ (le_abs_self (v-c))
      have h2 := cert (1-c) ⟨by linarith only [hc.2],by linarith only [hc.1]⟩ _
        (neg_le_abs (v-(1-c)))
      let k := (1-c)^2+c^2
      have pk : 0<k := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pos)
      have sum : k*(w-u-1+2*a)≤2*(e-a) := by dsimp only [k,d] at *; linarith only [h1,h2,id]
      have ae : a≤e := by
        by_contra! no; have p : 0<w-u-1+2*a := by linarith only [no,w0,u0]
        nlinarith only [sum,mul_pos pk p,no]
      refine ⟨ae,?_⟩; rintro rfl
      have gap := nonpos_of_mul_nonpos_right (show k*(w-u-1+2*a)≤0 by linarith only [sum]) pk
      have ueq : u=a := by linarith only [u0,w0,gap]
      have weq : w=1-a := by linarith only [u0,w0,gap]
      rw [ueq,weq] at h1 h2
      have coef : 0<2*c*(1-c) := mul_pos (by positivity) (by linarith only [half])
      refine ⟨ueq,?_,weq⟩; apply mul_left_cancel₀ coef.ne'
      dsimp only [d] at id; nlinarith only [h1,h2,id]

end MathlibExt.Probability
