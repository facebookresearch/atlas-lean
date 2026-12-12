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

/-- **Two squared truth-response correlations determine a binary reader up to complementation.**
Let $f,s$ be the two probabilities of reporting positive, conditional on a negative or
positive truth respectively. Both are interior and distinct. At prevalence $p$ the
reported-positive frequency is $m=f+(s-f)p$, and squared correlation is
$p(1-p)(s-f)^2/(m(1-m))$. Read this number at two distinct interior prevalences without
observing either report frequency. The only competing operating rates are the original
ones or their simultaneous complements.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Identification of the operating rates of a binary reader from two squared
truth-response correlations at known prevalences is proved here. -/
theorem two_prevalence_phi_inverse (f s g h p q : ℝ) (hf : f ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hg : g ∈ Set.Ioo (0 : ℝ) 1) (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (ne : p ≠ q) (signal : f ≠ s) :
    let V := fun x : ℝ => x*(1-x); let m := fun f s p : ℝ => (1-p)*f+p*s
    let R := fun f s p => V p*(s-f)^2/V (m f s p)
    ((R f s p=R g h p ∧ R f s q=R g h q) ↔ (f=g ∧ s=h) ∨ (g=1-f ∧ h=1-s)) := by
  intro V m R
  have vm a b z (a1 : a∈Set.Ioo (0:ℝ) 1) (b1 : b∈Set.Ioo (0:ℝ) 1) (z1 : z∈Set.Ioo (0:ℝ) 1) :
      0<V (m a b z) := by
    have pv : 0<m a b z := add_pos (mul_pos (sub_pos.mpr z1.2) a1.1) (mul_pos z1.1 b1.1)
    apply mul_pos pv; dsimp only [m]; nlinarith only [mul_pos (sub_pos.mpr z1.2) (sub_pos.mpr a1.2),
      mul_pos z1.1 (sub_pos.mpr b1.2)]
  let x := s-f; let y := h-g
  have form a b z : V (m a b z)=V a+(1-2*a)*(b-a)*z-(b-a)^2*z^2 := by dsimp only [V,m]; ring
  constructor
  · rintro ⟨e1,e2⟩; have nz : x≠0 := sub_ne_zero.mpr signal.symm
    have cross z (hz : z∈Set.Ioo (0:ℝ) 1) (e : R f s z=R g h z) :
        x^2*V (m g h z)=y^2*V (m f s z) := by
      have v := (div_eq_div_iff (vm f s z hf hs hz).ne' (vm g h z hg hh hz).ne').mp e
      apply mul_left_cancel₀ (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
      dsimp only [x,y]; dsimp only [V] at v ⊢; linear_combination v
    have c := cross p hp e1; have d := cross q hq e2
    have ny : y≠0 := by
      intro zero; rw [zero,zero_pow (by decide : 2≠0),zero_mul] at c
      exact mul_ne_zero (pow_ne_zero _ nz) (vm g h p hg hh hp).ne' c
    rw [form,form] at c d
    change x^2*(V g+(1-2*g)*y*p-y^2*p^2)=y^2*(V f+(1-2*f)*x*p-x^2*p^2) at c
    change x^2*(V g+(1-2*g)*y*q-y^2*q^2)=y^2*(V f+(1-2*f)*x*q-x^2*q^2) at d
    have B : x*(1-2*g)=y*(1-2*f) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nz ny) (sub_ne_zero.mpr ne))
      linear_combination c-d
    have A : x^2*V g=y^2*V f := by linear_combination c-x*y*p*B
    have square : x^2=y^2 := by
      dsimp only [V] at A
      linear_combination 4*A+(x*(1-2*g)+y*(1-2*f))*B
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq
    · rw [←eq] at B; have v := mul_left_cancel₀ nz B
      dsimp only [x,y] at eq; left; constructor <;> linarith only [v,eq]
    · have v : 1-2*g= -(1-2*f) := by
        apply mul_left_cancel₀ ny; rw [eq] at B; linear_combination -B
      dsimp only [x,y] at eq; right; constructor <;> linarith only [v,eq]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · exact ⟨rfl,rfl⟩
    have flip z : R f s z=R (1-f) (1-s) z := by
      dsimp only [R]; rw [show m (1-f) (1-s) z=1-m f s z by dsimp only [m]; ring]
      congr 1 <;> dsimp only [V] <;> ring
    exact ⟨flip p,flip q⟩

end MathlibExt.Probability
