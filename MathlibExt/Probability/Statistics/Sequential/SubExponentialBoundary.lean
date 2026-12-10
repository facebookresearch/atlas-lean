/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernsteinFactor
public import MathlibExt.Probability.Statistics.Sequential.Ville
import Mathlib.Tactic

/-!
# Uniform sub-exponential boundaries on a filtered probability space
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory

namespace MathlibExt.Probability.Statistics

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- **Sub-exponential uniform boundary.** On a filtered probability space with law $P$, let
$c$ be a real scale and $\alpha$ a crossing level. A measurable real boundary $u$
obeys $P(\exists t\geq1:S_t\geq u(V_t))\leq\alpha$ for every pair of adapted real processes
$S,V$ starting at zero with $V\geq0$ and satisfying the following condition. For each
$\lambda>0$ with $c\lambda<1$, there is a nonnegative supermartingale $L$ with
$\mathbb E L_0\leq1$ and $\exp(\lambda S_t-\psi_{E,c}(\lambda)V_t)\leq L_t$ a.s. at each $t$.
Here $\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$ for $c\ne0$, and
$\psi_{E,0}(\lambda)=\lambda^2/2$.
The predicate uses the fixed probability space and filtration and tests positive tilts only.

Source: Howard, Ramdas, McAuliffe and Sekhon, *Time-uniform, nonparametric, nonasymptotic
confidence sequences*, [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240), §2,
Definitions 1 and 2, with initial mean bound one. -/
def IsSubExponentialBoundary (μ : Measure Ω) (ℱ : Filtration ℕ m) (c α : ℝ)
    (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ S V : ℕ → Ω → ℝ,
    StronglyAdapted ℱ S → StronglyAdapted ℱ V → S 0 = 0 → V 0 = 0 → 0 ≤ V →
    (∀ l : ℝ, 0 < l → c * l < 1 → ∃ L : ℕ → Ω → ℝ,
      Supermartingale L ℱ μ ∧ 0 ≤ L ∧ (∫ ω, L 0 ω ∂μ) ≤ 1 ∧
      ∀ t, ∀ᵐ ω ∂μ, Real.exp (l * S t ω - empiricalBernsteinPsi c l * V t ω) ≤ L t ω) →
    μ.real {ω | ∃ t : ℕ, 0 < t ∧ u (V t ω) ≤ S t ω} ≤ α

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m}

/-- **Linear sub-exponential boundary.** On a filtered probability space, take a real scale $c$,
a positive tilt $\lambda$ with $c\lambda<1$, and $\alpha>0$.
Then $u(v)=(\log(1/\alpha)+\psi_{E,c}(\lambda)v)/\lambda$ is a uniform upper boundary with
crossing probability at most $\alpha$. The cumulant is $\psi_{E,0}(\lambda)=\lambda^2/2$
at zero scale and $\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$ otherwise.

Source: Howard, Ramdas, McAuliffe and Sekhon, *Time-uniform, nonparametric, nonasymptotic
confidence sequences*, [arXiv:1810.08240v9](https://arxiv.org/pdf/1810.08240), §2,
Lemma 1, equation (7), for the scaled exponential cumulant and initial mean bound one. -/
theorem isSubExponentialBoundary_linear {c l α : ℝ}
    (hl : 0 < l) (hlc : c * l < 1) (hα : 0 < α) :
    IsSubExponentialBoundary μ ℱ c α
      (fun v => (Real.log (1 / α) + empiricalBernsteinPsi c l * v) / l) := by
  refine ⟨by fun_prop, ?_⟩
  intro S V _ _ _ _ _ hcert
  obtain ⟨L, hL, hL0, hEL, hdom⟩ := hcert l hl hlc
  have ha : 0 < 1 / α := one_div_pos.mpr hα
  have hmono : {ω | ∃ t : ℕ, 0 < t ∧
      (Real.log (1 / α) + empiricalBernsteinPsi c l * V t ω) / l ≤ S t ω}
      ≤ᵐ[μ] {ω | ∃ t : ℕ, 1 / α ≤ L t ω} := by
    filter_upwards [ae_all_iff.mpr hdom] with ω hω
    rintro ⟨t, -, ht⟩
    refine ⟨t, le_trans ?_ (hω t)⟩
    rw [← Real.exp_log ha]
    apply Real.exp_le_exp.mpr
    linarith [(div_le_iff₀ hl).mp ht]
  have h₁ := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hmono)
  change μ.real _ ≤ μ.real _ at h₁
  have h₂ := (hL.ville_maximal_ineq hL0 ha).trans hEL
  have h₃ : μ.real {ω | ∃ t : ℕ, 1 / α ≤ L t ω} ≤ α := by
    apply le_of_mul_le_mul_left _ ha
    simpa [hα.ne'] using h₂
  exact h₁.trans h₃

end MathlibExt.Probability.Statistics
