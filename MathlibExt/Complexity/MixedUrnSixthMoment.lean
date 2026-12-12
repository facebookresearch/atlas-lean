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

/-- **Hidden replacement and independent sign noise leave a discrete sixth-moment set.**
Sample six signs from a balanced urn of $2n$ positions. An unobserved batch switch
chooses sampling with or without replacement, and independent sign flips have unknown
fidelity strictly between zero and one. Write $p$ for minus the observed pair moment
and $3pc$ for the quartet moment. Each eligible size leaves one possible sixth moment;
the signed predictions increase strictly with size. Both nuisance probabilities are
strictly interior, so neither the pure sampling scheme nor noiseless signs are used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses initial subsets of a random permutation.
The unread sixth-sign moment with both sampling-regime mixing and independent sign noise is
proved here. -/
theorem mixed_urn_sixth_moment (p c : ℝ) (pp : 0 < p) (pc : 0 < c) :
    let fit := fun (n : ℕ) (w h : ℝ) => w∈Ioo (0:ℝ) 1 ∧ h∈Ioo (0:ℝ) 1 ∧
      p=w*h^2/(2*n-1) ∧ 3*p*c=3*w*h^4/((2*n-1)*(2*n-3))
    let six := fun (n : ℕ) (w h : ℝ) => -15*w*h^6/((2*n-1)*(2*n-3)*(2*n-5))
    let good := fun (n : ℕ) => c*(2*n-3)<1 ∧ p*(2*n-1)<c*(2*n-3)
    let Y := fun (n : ℕ) => -15*p*c^2*(2*n-3)/(2*n-5)
    (∀ y : ℝ,(∃ n : ℕ,3≤n ∧ ∃ w h : ℝ,fit n w h ∧ six n w h=y) ↔
      ∃ n : ℕ,3≤n ∧ good n ∧ Y n=y) ∧ StrictMonoOn Y (Ici 3) := by
  intro fit six good Y
  have pos (n : ℕ) (hn : 3≤n) : (0:ℝ)<2*n-1 ∧ (0:ℝ)<2*n-3 ∧ (0:ℝ)<2*n-5 := by
    have h : (3:ℝ)≤n := by exact_mod_cast hn
    exact ⟨by linarith,by linarith,by linarith⟩
  constructor
  · intro y; constructor
    · rintro ⟨n,hn,w,h,⟨hw,hh,pair,four⟩,obs⟩; obtain ⟨a,b,d⟩ := pos n hn
      have P := (eq_div_iff a.ne').mp pair; have F := (eq_div_iff (mul_pos a b).ne').mp four
      have H : h^2=c*(2*n-3) := by
        apply mul_left_cancel₀ (mul_pos hw.1 (sq_pos_of_pos hh.1)).ne'
        linear_combination -F/3+c*(2*n-3)*P
      refine ⟨n,hn,⟨?_,?_⟩,?_⟩
      · rw [←H]; nlinarith only [mul_pos (sub_pos.mpr hh.2) (show 0<1+h by linarith only [hh.1])]
      · rw [P,←H]; nlinarith only [mul_pos (sub_pos.mpr hw.2) (sq_pos_of_pos hh.1)]
      · rw [←obs]; dsimp only [Y,six]
        apply (div_eq_div_iff d.ne' (mul_pos (mul_pos a b) d).ne').mpr
        linear_combination -15*(2*(n:ℝ)-5)*(h^4*P-p*(2*n-1)*(h^2+c*(2*n-3))*H)
    · rintro ⟨n,hn,⟨upper,lower⟩,rfl⟩; obtain ⟨a,b,d⟩ := pos n hn
      let h := sqrt (c*(2*n-3)); let w := p*(2*n-1)/(c*(2*n-3)); have k := mul_pos pc b
      have H : h^2=c*(2*n-3) := sq_sqrt k.le
      have ph : 0<h := sqrt_pos.mpr k; have pw : 0<w := div_pos (mul_pos pp a) k
      have W : w*(c*(2*n-3))=p*(2*n-1) := div_mul_cancel₀ _ k.ne'
      refine ⟨n,hn,w,h,⟨⟨pw,(div_lt_one k).mpr lower⟩,⟨ph,?_⟩,?_,?_⟩,?_⟩
      · nlinarith only [H,upper,ph,sq_nonneg (h-1)]
      · apply (eq_div_iff a.ne').mpr; rw [H]; exact W.symm
      · apply (eq_div_iff (mul_pos a b).ne').mpr
        linear_combination -3*(w*(h^2+c*(2*n-3))*H+c*(2*n-3)*W)
      · dsimp only [six,Y]; apply (div_eq_div_iff (mul_pos (mul_pos a b) d).ne' d.ne').mpr
        linear_combination -15*(2*(n:ℝ)-5)*(w*(h^4+h^2*(c*(2*n-3))+(c*(2*n-3))^2)*H+(c*(2*n-3))^2*W)
  · intro n hn m hm less; have lt : (n:ℝ)<m := by exact_mod_cast less
    apply (div_lt_div_iff₀ (pos n hn).2.2 (pos m hm).2.2).mpr
    nlinarith only [mul_pos (mul_pos pp (sq_pos_of_pos pc)) (sub_pos.mpr lt)]

end MathlibExt.Probability
