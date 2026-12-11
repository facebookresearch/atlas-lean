/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The scalar exponential factor for empirical Bernstein bounds
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

/-- **Scaled exponential cumulant.** At positive scale $c$ and $0\leq\lambda<1/c$,
$\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$.
At zero scale its value is the Gaussian cumulant $\lambda^2/2$. At nonzero scale the formula
uses the total real logarithm: for $x<0$, $\log x=\log|x|$, and $\log 0=0$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§2, the scaled exponential cumulant after Definition 2, p. 1060. -/
noncomputable def empiricalBernsteinPsi (c l : ℝ) : ℝ :=
  if c = 0 then l ^ 2 / 2 else (-Real.log (1 - c * l) - c * l) / c ^ 2

/-- **One-step empirical Bernstein inequality.** For scale $c>0$, tilt $0<\lambda<1/c$
and residual $x\geq-c$, let $\psi=(-\log(1-c\lambda)-c\lambda)/c^2$. Then
$\exp(\lambda x-\psi x^2)\leq 1+\lambda x$.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991. [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240v9),
Appendix A.8, proof of Theorem 4
(the unit-scale inequality preceding (89), attributed there to Fan, Grama and Liu);
the source does not state the general scale-$c$ form separately. -/
theorem empiricalBernstein_factor_le {c l x : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hlc : c * l < 1) (hx : -c ≤ x) :
    Real.exp (l * x - empiricalBernsteinPsi c l * x ^ 2) ≤ 1 + l * x := by
  let f (s : ℝ) := Real.log (1 + s * x) - s * x + empiricalBernsteinPsi c s * x ^ 2
  have hpos (s : ℝ) (hs : s ∈ Set.Icc 0 l) : 0 < 1 - c * s ∧ 0 < 1 + s * x := by
    have hcs := mul_le_mul_of_nonneg_left hs.2 hc.le
    have hsx := mul_le_mul_of_nonneg_left hx hs.1
    constructor <;> nlinarith
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 l) : HasDerivAt f
      (s ^ 2 * x ^ 2 * (c + x) / ((1 - c * s) * (1 + s * x))) s := by
    obtain ⟨hcs, hsx⟩ := hpos s hs
    have h₁ := (hasDerivAt_id s).mul_const x
    have h₂ := (hasDerivAt_id s).const_mul c
    have h₃ := (h₁.const_add 1).log hsx.ne'
    have h₄ := (h₂.const_sub 1).log hcs.ne'
    convert (((h₃.sub h₁).add (((h₄.neg.sub h₂).div_const (c ^ 2)).mul_const (x ^ 2)))) using 1
    · funext y
      simp [f, empiricalBernsteinPsi, hc.ne']
    · simp only [id_eq, one_mul, mul_one]
      field_simp [hc.ne', hcs.ne', hsx.ne']
      ring_nf
      field_simp [show 1 - s * c ≠ 0 by nlinarith]
      ring
  have hm : MonotoneOn f (Set.Icc 0 l) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h := interior_subset hs
      obtain ⟨hcs, hsx⟩ := hpos s h
      rw [(hd s h).deriv]
      have hcx : 0 ≤ c + x := by linarith
      positivity
  have h := hm (Set.left_mem_Icc.mpr hl.le) (Set.right_mem_Icc.mpr hl.le) hl.le
  have hf : 0 ≤ f l := by simpa [f, empiricalBernsteinPsi, hc.ne'] using h
  have hp := (hpos l (Set.right_mem_Icc.mpr hl.le)).2
  rw [← Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  dsimp [f] at hf
  linarith

end MathlibExt.Probability.Statistics
