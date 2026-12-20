/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WeightedGaussianObservation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open ProbabilityTheory Real Finset
open scoped BigOperators

/-- **Gaussian score matching separates location error and precision error exactly.**
For a nonempty finite sample of $n$ real observations $x_i$, let $m=\frac1n\sum_i x_i$ and
$w=\frac1n\sum_i(x_i-m)^2$, and assume $w>0$. For a candidate mean $a\in\mathbb R$ and
variance $v>0$, let the score be the sample average of $(\ell')^2+2\ell''$ at the $x_i$, where
$\ell(y)$ is the log of the Gaussian density with mean $a$ and variance $v$ and derivatives
are in $y$. Then the score equals $-1/w+(a-m)^2/v^2+w(1/v-1/w)^2$, so over $a\in\mathbb R$,
$v>0$ its minimum is $-1/w$, attained only at $(a,v)=(m,w)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density and
Proposition 11.28, p. 335, uses its derivative in Gaussian integration by parts. The
finite-sample Gaussian score-matching objective from first and second spatial derivatives of log
density, its exact excess risk and its unique fit at positive empirical variance are proved
here. -/
theorem gaussian_score_matching_risk_gap {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) :
    let m := 𝔼 i,x i
    let w := 𝔼 i,(x i-m)^2
    let L := fun (a : ℝ) (v : NNReal) y => log (gaussianPDFReal a v y)
    let score := fun a v => 𝔼 i,((deriv (L a v) (x i))^2+2*deriv (deriv (L a v)) (x i))
    0<w → (∀ a v,v≠0 → score a v= -1/w+(a-m)^2/(v:ℝ)^2+w*(1/v-1/w)^2) ∧
      ∃! θ : ℝ × NNReal,θ.2≠0 ∧ score θ.1 θ.2= -1/w := by
  intro m w L score wp
  have identity a (v : NNReal) (hv : v≠0) : score a v= -1/w+(a-m)^2/(v:ℝ)^2+w*(1/v-1/w)^2 := by
    have : NeZero v := ⟨hv⟩
    have d : deriv (L a v)=fun y => (a-y)/(v:ℝ) := by
      funext y
      have h := (hasDerivAt_gaussianPDFReal_argument a v y).log (gaussianPDFReal_pos a v y hv).ne'
      rw [show deriv (L a v) y=_ from h.deriv]; field_simp [(gaussianPDFReal_pos a v y hv).ne']
    have dd y : deriv (deriv (L a v)) y= -1/(v:ℝ) := by
      rw [d]
      exact (((hasDerivAt_const y a).sub (hasDerivAt_id y)).div_const (v:ℝ)).deriv.trans (by simp)
    have moments : (𝔼 i,(a-x i)^2)=w+(a-m)^2 := by
      have e i : (a-x i)^2=(x i-m)^2+(a-m)^2+(-2*(a-m))*(x i-m) := by ring
      simp_rw [e,expect_add_distrib,←mul_expect,expect_sub_distrib,Fintype.expect_const]
      change _=w+(a-m)^2
      dsimp only [w,m]; ring
    dsimp only [score]
    simp_rw [expect_add_distrib,dd,d,div_pow,←expect_div,Fintype.expect_const,moments]
    field_simp [wp.ne']; ring
  refine ⟨identity,?_⟩; let v : NNReal := ⟨w,wp.le⟩
  have vn : v≠0 := by intro e; exact wp.ne' (congrArg NNReal.toReal e)
  refine ⟨(m,v),⟨vn,?_⟩,?_⟩
  · rw [identity _ _ vn]; change -1/w+(m-m)^2/w^2+w*(1/w-1/w)^2=_; ring
  · rintro ⟨a,u⟩ ⟨un,eq⟩; simp only at eq un; rw [identity _ _ un] at eq
    have up : 0<(u:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr un)
    have l : 0≤(a-m)^2/(u:ℝ)^2 := by positivity
    have r : 0≤w*(1/(u:ℝ)-1/w)^2 := by positivity
    have z : (a-m)^2/(u:ℝ)^2=0 := by linarith only [eq,l,r]
    have t : w*(1/(u:ℝ)-1/w)^2=0 := by linarith only [eq,l,r]
    have ae := sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp z).resolve_right
      (pow_ne_zero _ up.ne')))
    have inv := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left wp.ne'))
    have ve : (u:ℝ)=w := by field_simp [up.ne',wp.ne'] at inv; linarith
    exact Prod.ext ae (Subtype.ext ve)

end MathlibExt.Probability
