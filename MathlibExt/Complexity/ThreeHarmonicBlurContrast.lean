/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Three harmonics separate phase separation from Gaussian blur and uniform contamination.**
For a symmetric pair of offsets with cosine $c$, blur factor $z$ and visible fraction
$g$, harmonic $j$ is attenuated by $gz^{j^2}$. On the branch $3/4<c^2<1$ with $c>0$,
three positive amplitudes recover all three parameters. The shape contrast loses
quadratic resolution as $c^2$ approaches one, although exact identification persists.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, describes the standard Gaussian. The inverse for
three harmonics with an unknown uniform background is proved here. -/
theorem three_harmonic_blur_contrast (c z g C Z G : ℝ) (pc : 0 < c) (pC : 0 < C)
    (ac : c ^ 2 ∈ Ioo (3 / 4 : ℝ) 1) (aC : C ^ 2 ∈ Ioo (3 / 4 : ℝ) 1)
    (pz : z ∈ Ioo (0 : ℝ) 1) (pZ : Z ∈ Ioo (0 : ℝ) 1)
    (pg : g ∈ Ioo (0 : ℝ) 1) (pG : G ∈ Ioo (0 : ℝ) 1) :
    let R := fun c z g : ℝ => (g*z*c,g*z^4*(2*c^2-1),g*z^9*c*(4*c^2-3))
    let H := fun v : ℝ × ℝ × ℝ => (v.2.2/v.1)^3/(v.2.1/v.1)^8
    let f := fun y : ℝ => (4*y-3)^3*y^4/(2*y-1)^8
    H (R c z g)=f (c^2) ∧ StrictMonoOn f (Ioo (3/4:ℝ) 1) ∧
      ((R c z g=R C Z G) ↔ c=C ∧ z=Z ∧ g=G) ∧
      ∃ q : ℝ → ℝ,ContinuousAt q 1 ∧ q 1=10 ∧ ∀ y∈Ioo (3/4:ℝ) 1,1-f y=(1-y)^2*q y := by
  intro R H f
  have form c z g (pc : 0<c) (pz : 0<z) (pg : 0<g) (h : 3/4<c^2) : H (R c z g)=f (c^2) := by
    have e : 0<2*c^2-1 := by linarith only [h]
    dsimp only [R,H,f]; field_simp
  have mono : StrictMonoOn f (Ioo (3/4:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · intro y hy; dsimp only [f]; have nz : 2*y-1≠0 := by linarith only [hy.1]
      fun_prop (disch := positivity)
    · intro y hy; have h := interior_subset hy; have p : 0<4*y-3 := by linarith only [h.1]
      have d : 0<2*y-1 := by linarith only [h.1]
      have py : 0<y := by linarith only [h.1]
      have term := (hasDerivAt_pow 3 (4*y-3)).comp y (((hasDerivAt_id y).const_mul 4).sub_const 3)
      have a := term.mul (hasDerivAt_pow 4 y)
      have b := (hasDerivAt_pow 8 (2*y-1)).comp y (((hasDerivAt_id y).const_mul 2).sub_const 1)
      have id : deriv f y=(4*y-3)^2*y^3*4*(1-y)*(2*y+3)/(2*y-1)^9 := by
        rw [show deriv f y=_ from (a.div b (pow_pos d 8).ne').deriv]
        dsimp only [id_eq,Pi.mul_apply,Function.comp_apply,Pi.pow_apply]
        apply (div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 8 d.ne')) (pow_ne_zero 9 d.ne')).mpr
        ring
      rw [id]; have small := sub_pos.mpr h.2; positivity
  refine ⟨form _ _ _ pc pz.1 pg.1 ac.1,mono,?_,?_⟩
  · constructor
    · intro eq; have sh := congrArg H eq; change H (R c z g)=H (R C Z G) at sh
      rw [form _ _ _ pc pz.1 pg.1 ac.1,form _ _ _ pC pZ.1 pG.1 aC.1] at sh
      have same := (sq_eq_sq₀ pc.le pC.le).mp (mono.injOn ac aC sh); subst C
      obtain ⟨a,b,_⟩ := (show _ ∧ _ ∧ _ by simpa only [R,Prod.mk.injEq] using eq)
      have ze : z^3=Z^3 := by
        have factor : 0<2*c^2-1 := by linarith only [ac.1]
        apply mul_left_cancel₀ (mul_pos (mul_pos pg.1 pz.1) factor).ne'
        have e := mul_right_cancel₀ pc.ne' a; linear_combination b-(2*c^2-1)*Z^3*e
      have zz := (pow_left_inj₀ pz.1.le pZ.1.le (by decide : 3≠0)).mp ze; subst Z
      exact ⟨rfl,rfl,mul_right_cancel₀ pz.1.ne' (mul_right_cancel₀ pc.ne' a)⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl
  · let q := fun y : ℝ => (1-14*y+83*y^2-268*y^3+528*y^4-576*y^5+256*y^6)/(2*y-1)^8
    refine ⟨q,by dsimp only [q]; fun_prop (disch := norm_num),by norm_num [q],?_⟩
    intro y h; have d : 2*y-1≠0 := by linarith only [h.1]
    dsimp only [q,f]
    rw [←mul_div_assoc,sub_div' (pow_ne_zero 8 d),div_left_inj₀ (pow_ne_zero 8 d)]; ring

end MathlibExt.Probability
