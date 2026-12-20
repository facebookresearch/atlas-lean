/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open MeasureTheory ProbabilityTheory Complex

/-- **Characteristic-function samples at 1 and at an irrational frequency identify a Gaussian
law.** Let $a,b$ be real means and $v,w$ nonnegative variances. At a nonzero frequency $u$,
the characteristic functions of the two Gaussian laws agree exactly when $v=w$ and
$u(a-b)\in 2\pi\mathbb Z$. Equal samples at frequency $1$ and at an irrational frequency $t$
hold exactly when $a=b$ and $v=w$. Variance zero is allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, introduces the standard Gaussian and equation
(11.6), p. 336, gives its real moment-generating function. The complex characteristic-function
identification from the frequencies $1$ and $t$, and the single-frequency period ambiguity,
are proved here for arbitrary means and nonnegative variances. -/
theorem gaussian_two_frequency_identification (a b : ℝ) (v w : NNReal) (t : ℝ) (ht : Irrational t) :
    let F := fun m (s : NNReal) u => charFun (gaussianReal m s) u
    (∀ u : ℝ,u≠0 → (F a v u=F b w u ↔ v=w ∧ ∃ k : ℤ,u*(a-b)=k*(2*Real.pi))) ∧
      ((F a v 1=F b w 1 ∧ F a v t=F b w t) ↔ a=b ∧ v=w) := by
  intro F
  have one u (nz : u≠0) : F a v u=F b w u ↔ v=w ∧ ∃ k : ℤ,u*(a-b)=k*(2*Real.pi) := by
    dsimp only [F]; simp_rw [charFun_gaussianReal]; rw [exp_eq_exp_iff_exists_int]; constructor
    · rintro ⟨k,eq⟩; have re := congrArg Complex.re eq; have im := congrArg Complex.im eq
      have same : v=w := by simpa [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,nz] using re
      have phase : u*a=u*b+k*(2*Real.pi) := by
        simpa [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] using im
      exact ⟨same,k,by linarith only [phase]⟩
    · rintro ⟨rfl,k,eq⟩; refine ⟨k,?_⟩
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; linarith only [eq]
  refine ⟨one,⟨?_,?_⟩⟩
  · rintro ⟨l,r⟩; obtain ⟨vw,k,hk⟩ := (one 1 one_ne_zero).mp l; rw [one_mul] at hk
    obtain ⟨_,j,hj⟩ := (one t ht.ne_zero).mp r
    by_cases z : k=0
    · exact ⟨sub_eq_zero.mp (by simpa [z] using hk),vw⟩
    · exfalso; apply ht.ne_rational j k; apply (eq_div_iff (by exact_mod_cast z : (k:ℝ)≠0)).mpr
      apply mul_right_cancel₀ (show 2*Real.pi≠0 by positivity); rw [mul_assoc,←hk,hj]
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
