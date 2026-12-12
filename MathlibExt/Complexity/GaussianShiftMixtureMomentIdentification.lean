/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BrownianMotion.BrownianMomentBound
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Real

/-- **Two even moments identify the variance and absolute shift of a symmetric Gaussian mixture.**
Add an independent fair choice of $+a$ or $-a$ to a centered Gaussian of variance $v$.
For the resulting moments $M_2,M_4$, the deficit $3M_2^2-M_4$ equals $2a^4$. Consequently
the two moments recover $|a|$ and $v$, including absent separation and zero component variance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, specifies the standard Gaussian density, and
equation (11.6), p. 336, gives its moment-generating function. The moment-based identification
of a symmetric equal-weight two-shift mixture, including degenerate components, is proved here;
this is distinct from the book's Gaussian moment calculation. -/
theorem gaussian_shift_mixture_moment_identification (a : ℝ) (v : NNReal) :
    let M := fun b (w : NNReal) (k : ℕ) => ∫ x : ℝ, ((x+b)^k+(x-b)^k)/2 ∂gaussianReal 0 w
    let u := M a v 2
    let t := M a v 4
    u=a^2+v ∧ t=3*(v:ℝ)^2+6*a^2*v+a^4 ∧ 3*u^2-t=2*a^4 ∧
      ∀ b w,(M b w 2=u ∧ M b w 4=t) ↔ |b|=|a| ∧ w=v := by
  intro M u t
  have data (b : ℝ) (w : NNReal) : M b w 2=b^2+w ∧ M b w 4=3*(w:ℝ)^2+6*b^2*w+b^4 := by
    let μ := gaussianReal 0 w
    have second : (∫ x : ℝ,x^2 ∂μ)=(w:ℝ) := by
      have h := variance_eq_integral (μ := μ) (X := fun x : ℝ => x) measurable_id.aemeasurable
      simpa [μ] using h.symm
    have i2 : Integrable (fun x : ℝ => x^2) μ := (memLp_id_gaussianReal 2).integrable_sq
    have i4 : Integrable (fun x : ℝ => x^4) μ := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := w) 4).integrable_norm_pow (by norm_num)
      have even : ∀ x : ℝ,|x|^4=x^4 := by
        intro x; exact (Even.pow_abs (by decide : Even 4) _)
      simpa only [Real.norm_eq_abs,id_eq,even,μ] using h
    have e2 x : ((x+b)^2+(x-b)^2)/2=x^2+b^2 := by ring
    have e4 x : ((x+b)^4+(x-b)^4)/2=x^4+(6*b^2)*x^2+b^4 := by ring
    dsimp only [M]; simp_rw [e2,e4]
    change (∫ x : ℝ,x^2+b^2 ∂μ)=_ ∧ (∫ x : ℝ,x^4+(6*b^2)*x^2+b^4 ∂μ)=_
    constructor
    · rw [integral_add i2 (integrable_const _),second,integral_const,probReal_univ,one_smul]; ring
    · have sumI : Integrable (fun x : ℝ => x^4+(6*b^2)*x^2) μ := i4.add (i2.const_mul _)
      rw [integral_add sumI (integrable_const _),integral_add i4 (i2.const_mul _),
        integral_const_mul,second,integral_const,probReal_univ,one_smul]
      dsimp only [μ]; rw [StatMech.SLE.integral_pow_four_gaussianReal]
  have deficit b w : 3*(M b w 2)^2-M b w 4=2*b^4 := by rw [(data b w).1,(data b w).2]; ring
  refine ⟨(data a v).1,(data a v).2,deficit a v,?_⟩; intro b w; constructor
  · rintro ⟨m2,m4⟩; have e := deficit b w; rw [m2,m4,deficit a v] at e
    have eq4 : b^4=a^4 := by linarith only [e]
    have eq : |b|=|a| := (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by decide : (4:ℕ)≠0)).mp (by
      simpa only [Even.pow_abs (by decide : Even 4)] using eq4)
    have sqb := congrArg (fun z : ℝ => z^2) eq; simp only [sq_abs] at sqb
    rw [(data b w).1] at m2; change b^2+(w:ℝ)=M a v 2 at m2; rw [(data a v).1] at m2
    exact ⟨eq,Subtype.ext (by rw [sqb] at m2; exact add_left_cancel m2)⟩
  · rintro ⟨e,rfl⟩; rcases abs_eq_abs.mp e with l|l
    · rw [l]; exact ⟨rfl,rfl⟩
    · rw [l]; simp [u,t,(data ..).1,(data ..).2]; ring

end MathlibExt.Probability
