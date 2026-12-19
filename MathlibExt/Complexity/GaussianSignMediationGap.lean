/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

private lemma sinScale {c t : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) (π / 2)) :
    sin (c*t) < sin (c*(π / 2))*sin t := by
  let F := fun x => c*cos (c*x)*sin x-sin (c*x)*cos x
  have cx x : HasDerivAt (fun z : ℝ => c*z) c x := by simpa using (hasDerivAt_id x).const_mul c
  have df x : HasDerivAt F ((1-c^2)*sin (c*x)*sin x) x := by
    have z := ((((cx x).cos.const_mul c).mul (hasDerivAt_sin x)).fun_sub
      (((cx x).sin).mul (hasDerivAt_cos x)))
    convert z using 1; ring
  have sins x (hx : x∈Ioo (0 : ℝ) (π / 2)) : 0<sin x ∧ 0<sin (c*x) := by
    have xp := hx.1; have xu := hx.2; have scale := mul_lt_of_lt_one_left xp hc.2
    exact ⟨sin_pos_of_pos_of_lt_pi xp (by linarith only [xu,pi_pos]),
      sin_pos_of_pos_of_lt_pi (mul_pos hc.1 xp) (by linarith only [scale,xu,pi_pos])⟩
  have inc : StrictMonoOn F (Icc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x _ => (df x).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Icc] at hx; rw [(df x).deriv]
    have c2 : 0<1-c^2 := by nlinarith only [mul_pos (sub_pos.mpr hc.2) (add_pos one_pos hc.1)]
    exact mul_pos (mul_pos c2 (sins x hx).2) (sins x hx).1
  let H := fun x => sin (c*x)/sin x
  have nz x (hx : x∈Ioc (0 : ℝ) (π / 2)) : sin x≠0 :=
    (sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2,pi_pos])).ne'
  have dh x (hx : x∈Ioc (0 : ℝ) (π / 2)) : HasDerivAt H (F x/(sin x)^2) x := by
    convert ((cx x).sin.div (hasDerivAt_sin x) (nz x hx)) using 1; dsimp [H,F]; ring
  have order : StrictMonoOn H (Ioc 0 (π / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
      (fun x hx => (dh x hx).continuousAt.continuousWithinAt)
    intro x hx; rw [interior_Ioc] at hx; rw [(dh x ⟨hx.1,hx.2.le⟩).deriv]
    have v := inc ⟨le_rfl,pi_div_two_pos.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1
    rw [show F 0=0 by simp [F]] at v; exact div_pos v (sq_pos_of_pos (sins _ hx).1)
  have h := order ⟨ht.1,ht.2.le⟩ ⟨pi_div_two_pos,le_rfl⟩ ht.2
  dsimp only [H] at h; rw [sin_pi_div_two,div_one] at h
  exact (div_lt_iff₀ (sins _ ht).1).mp h

/-- **Positive dependence survives when a Gaussian mediator is reduced to its sign.**
Let $a,b$ be strictly between zero and one, with endpoint correlation $ab$ as in a
standard Gaussian Markov triple. For the sign-correlation link $g(x)=2\arcsin(x)/\pi$,
$g(ab)>g(a)g(b)$. In particular suppose a two-by-two table of endpoint signs given
the positive middle sign has mass one and sign means $g(a),g(b)$ and product mean
$g(ab)$. Its determinant is strictly positive, so the two endpoints are not conditionally
independent in that table. The table hypotheses specify the sign calibration explicitly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Sheppard’s Formula, p. 120, gives the quadrant law of two standard
Gaussians. The strict dependence left by a binary middle reading is proved here. -/
theorem gaussian_sign_mediation_gap (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    let g := fun x => 2*arcsin x/π
    g a*g b<g (a*b) ∧ ∀ A B C D : ℝ,A+B+C+D=1 → A+B-C-D=g a → A+C-B-D=g b →
      A+D-B-C=g (a*b) → 4*(A*D-B*C)=g (a*b)-g a*g b ∧ 0<A*D-B*C := by
  intro g; let t := arcsin a; let c := 2*arcsin b/π
  have tpos : t∈Ioo (0 : ℝ) (π / 2) := ⟨arcsin_pos.mpr ha.1,arcsin_lt_pi_div_two.mpr ha.2⟩
  have cpos : c∈Ioo (0 : ℝ) 1 := ⟨div_pos (mul_pos two_pos (arcsin_pos.mpr hb.1)) pi_pos,
    (div_lt_one pi_pos).mpr (by linarith only [arcsin_lt_pi_div_two.mpr hb.2])⟩
  have st : sin t=a := sin_arcsin (by linarith only [ha.1]) ha.2.le
  have sc : c*(π / 2)=arcsin b := by dsimp only [c]; field_simp
  have sl := sinScale cpos tpos
  rw [sc,sin_arcsin (by linarith only [hb.1]) hb.2.le,st,mul_comm b a] at sl
  have ab : a*b∈Ioo (0 : ℝ) 1 := ⟨mul_pos ha.1 hb.1,(mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2⟩
  have rel : c*t<arcsin (a*b) := by
    apply (strictMonoOn_sin.lt_iff_lt (show c*t∈Icc (-(π / 2)) (π / 2) from
      ⟨by linarith only [mul_pos cpos.1 tpos.1,pi_pos],
        (mul_le_of_le_one_left tpos.1.le cpos.2.le).trans tpos.2.le⟩)
      (arcsin_mem_Icc _)).mp; rwa [sin_arcsin (by linarith only [ab.1]) ab.2.le]
  have strict : g a*g b<g (a*b) := by
    change (2*t/π)*c<2*arcsin (a*b)/π; apply (lt_div_iff₀ pi_pos).mpr
    calc
      _ = 2*(c*t) := by field_simp
      _ < _ := by linarith only [rel]
  refine ⟨strict,?_⟩; intro A B C D sum ea eb ep
  have id : 4*(A*D-B*C)=g (a*b)-g a*g b := by
    rw [←ea,←eb,←ep]; nlinarith only [congrArg (fun z : ℝ => z*(A+D-B-C)) sum]
  exact ⟨id,by linarith only [strict,id]⟩

end MathlibExt.Probability
