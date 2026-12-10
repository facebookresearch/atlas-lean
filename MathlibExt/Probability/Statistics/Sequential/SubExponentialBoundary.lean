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

/-- **Sub-exponential uniform boundary.** Fix a measure $\mu$, a filtration, a real scale $c$,
a crossing level $\alpha$, and a measurable real boundary $u$. The crossing event
$\{\exists t\ge1:S_t\ge u(V_t)\}$ has real-valued measure at most $\alpha$ for all adapted
real processes $S,V$ starting at zero with $V\geq0$ and satisfying the following condition. For each
$\lambda>0$ with $c\lambda<1$, there is a nonnegative supermartingale $L$ with
$\mathbb E L_0\leq1$ and $\exp(\lambda S_t-\psi_{E,c}(\lambda)V_t)\leq L_t$ a.s. at each $t$.
Here $\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$ for $c\ne0$, and
$\psi_{E,0}(\lambda)=\lambda^2/2$.
The source ranges over sub-exponential pairs on arbitrary filtered probability spaces. This
predicate fixes the measure and filtration, requires a measurable boundary and nonnegative
witnesses, and tests positive tilts only. For a measure that is not finite, Lean assigns
real-valued measure zero to any set of infinite measure.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§2, Definition 1, (2.2)–(2.3), p. 1059, and Definition 2, (2.4), p. 1060, with initial
mean bound one. -/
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
Then $u(v)=(\log(1/\alpha)+\psi_{E,c}(\lambda)v)/\lambda$ is a measurable sub-exponential
uniform boundary at scale $c$ with crossing probability at most $\alpha$ on this space.
The cumulant is $\psi_{E,0}(\lambda)=\lambda^2/2$
at zero scale and $\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$ otherwise.

Source: S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021),
DOI 10.1214/20-AOS1991,
[publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf),
§2, Lemma 1, (2.5), p. 1061, for the scaled exponential cumulant and initial mean bound
one (the source states the bound for $0<\alpha<1$). -/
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
