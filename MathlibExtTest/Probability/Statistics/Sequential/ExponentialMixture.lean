/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.ExponentialMixture
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for exponential mixtures of conditionally sub-Gaussian increments

* A Dirac mixing measure at `a` gives the single exponential `exp (a s - a² v / 2)`; at `a = 2`,
  `v = 1`, `s = 3` it is `exp 4`.
* For the standard Gaussian mixing measure `N(0, 1)`: the mixture is nonnegative at
  `(v, s) = (2, -3)`, equals `1` at `(0, 0)`, and is measurable in `s` at `v = 1`.
* The hypotheses are satisfiable with a nonzero increment: on `(ℝ, N(0, 1))`, with the filtration
  trivial at time `0` and Borel afterwards, the identity is conditionally `1`-sub-Gaussian given
  the trivial σ-algebra, so the increments `X_1 = ω`, `X_n = 0` for `n ≥ 2` satisfy the
  hypotheses and the mixture over `N(0, 1)` along them is a supermartingale; Ville's maximal
  inequality (`Supermartingale.ville_maximal_ineq`) then gives `a · P(∃ n, a ≤ M_n) ≤ 1` for
  `a > 0`.
* Zero increments are conditionally `1`-sub-Gaussian, and the deterministic process
  `n ↦ ∫ exp (-λ² n / 2) dH(λ)` is then a supermartingale.
* Along any conditionally `1`-sub-Gaussian increments, the expected value of the mixture is at
  most `1` at every time, and Ville's maximal inequality gives the same bound.

Test matrix: `expTiltMixture` (Dirac evaluations), `expTiltMixture_nonneg` and
`expTiltMixture_zero_zero` (Gaussian mixing measure), `measurable_expTiltMixture` (Gaussian
mixing measure, a measurable superlevel set), `supermartingale_expTiltMixture` (the one-step
Gaussian increment, zero increments, and arbitrary increments).

Only `hasCondSubgaussianMGF_zero_one` is public, for the tests of the normal mixture boundary; it
is tested here on `(ℝ, N(0, 1))` with the trivial σ-algebra and along the one-step filtration.
The other declarations of this module are private to it.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

namespace MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture

/-- A Dirac mixing measure at `a` gives the single exponential `exp (a s - a² v / 2)`. -/
example (a v s : ℝ) : expTiltMixture (Measure.dirac a) v s = exp (a * s - a ^ 2 * v / 2) := by
  simp [expTiltMixture]

/-- At `a = 2`, `v = 1` and `s = 3` it is `exp (6 - 2) = exp 4`. -/
example : expTiltMixture (Measure.dirac 2) 1 3 = exp 4 := by
  simp only [expTiltMixture, integral_dirac]
  norm_num

/-- For the standard Gaussian mixing measure, the mixture at `(v, s) = (2, -3)` is nonnegative. -/
example : 0 ≤ expTiltMixture (gaussianReal 0 1) 2 (-3) := expTiltMixture_nonneg _ 2 (-3)

/-- For the standard Gaussian mixing measure, the mixture at `(0, 0)` is `1`. -/
example : expTiltMixture (gaussianReal 0 1) 0 0 = 1 := expTiltMixture_zero_zero _

/-- For the standard Gaussian mixing measure, the mixture at `v = 1` is measurable in `s`, so the
set of `s` at which it is at least `1` is measurable. -/
example : MeasurableSet {s : ℝ | 1 ≤ expTiltMixture (gaussianReal 0 1) 1 s} :=
  measurableSet_le measurable_const (measurable_expTiltMixture _ 1)

/-- The mixture is nonnegative. -/
example (H : Measure ℝ) (v s : ℝ) : 0 ≤ expTiltMixture H v s := expTiltMixture_nonneg H v s

/-- Along the partial sums, the mixture starts at `1`. -/
example (H : Measure ℝ) [IsProbabilityMeasure H] {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    expTiltMixture H (0 : ℕ) (∑ i ∈ range 0, X (i + 1) ω) = 1 := by
  simp

section Process

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **The zero increment is conditionally $1$-sub-Gaussian.** Let $(\Omega, \mathcal F, P)$ be a
probability space whose measurable space is standard Borel, and let $\mathcal G$ be a
sub-σ-algebra of $\mathcal F$. Then the zero random variable is conditionally $1$-sub-Gaussian
given $\mathcal G$: for every $\lambda \in \mathbb R$ the variable $\exp(\lambda \cdot 0) = 1$ is
$P$-integrable, and outside a $P$-null set of $\mathcal G$, every $\omega$ satisfies, for every
$\lambda \in \mathbb R$,
$\int \exp(\lambda \cdot 0)\, \kappa(\omega, d\omega') \le \exp(\lambda^2 / 2)$, where $\kappa$
is the regular conditional distribution of $P$ given $\mathcal G$.

In Lean, the condition is `HasCondSubgaussianMGF m hm (fun _ ↦ 0) 1 μ`, stated with the
conditional expectation kernel `condExpKernel μ m` as $\kappa$.

Source: derived here, as an instance of the hypothesis of `supermartingale_expTiltMixture`, whose
source is S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric,
nonasymptotic confidence sequences*, Ann. Statist. 49(2) (2021), 1055–1080,
doi:10.1214/20-AOS1991 (also arXiv:1810.08240v9, numbered differently), read in the
publisher's copy
<https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf>
whose numbering and pages are given: Section 3.2, Lemma 2, (3.6), pp. 1064–1065, in the
sub-Gaussian case; the source does not state this instance. -/
public theorem hasCondSubgaussianMGF_zero_one {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    HasCondSubgaussianMGF m hm (fun _ ↦ 0) 1 μ :=
  Kernel.HasSubgaussianMGF.mk (fun t ↦ by simp [condExpKernel_comp_trim])
    (ae_of_all _ fun ω' t ↦ by
      have h1 : (1 : ℝ) ≤ exp (((1 : ℝ≥0) : ℝ) * t ^ 2 / 2) := one_le_exp (by positivity)
      simpa [mgf] using h1)

/-- On `(ℝ, N(0, 1))`, the zero increment is conditionally `1`-sub-Gaussian given the trivial
σ-algebra. -/
example : HasCondSubgaussianMGF (⊥ : MeasurableSpace ℝ) bot_le (fun _ ↦ (0 : ℝ)) 1
    (gaussianReal 0 1) :=
  hasCondSubgaussianMGF_zero_one bot_le

/-- With zero increments, the deterministic process `n ↦ ∫ exp (-λ² n / 2) dH(λ)` is a
supermartingale. -/
example (H : Measure ℝ) [IsProbabilityMeasure H] :
    Supermartingale (fun (n : ℕ) (_ : Ω) ↦ expTiltMixture H n 0) ℱ μ := by
  simpa using supermartingale_expTiltMixture (μ := μ) (ℱ := ℱ) (X := fun _ _ ↦ 0) H
    (fun _ ↦ stronglyMeasurable_const) fun i ↦ hasCondSubgaussianMGF_zero_one (ℱ.le i)

variable {X : ℕ → Ω → ℝ} (H : Measure ℝ) [IsProbabilityMeasure H]
  (hX : StronglyAdapted ℱ X) (hSG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ)
include hX hSG

/-- The expected value of the mixture is at most `1` at every time. -/
example (n : ℕ) : ∫ ω, expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω) ∂μ ≤ 1 := by
  have h := (supermartingale_expTiltMixture H hX hSG).setIntegral_le (Nat.zero_le n)
    (s := Set.univ) MeasurableSet.univ
  simpa using h

/-- Ville's maximal inequality for the mixture: `a · P(∃ n, a ≤ M_n) ≤ 1` for `a > 0`. -/
example {a : ℝ} (ha : 0 < a) :
    a * μ.real {ω | ∃ n : ℕ, a ≤ expTiltMixture H n (∑ i ∈ range n, X (i + 1) ω)} ≤ 1 := by
  have h := (supermartingale_expTiltMixture H hX hSG).ville_maximal_ineq
    (fun _ _ ↦ expTiltMixture_nonneg _ _ _) ha
  simpa using h

end Process

section OneGaussianStep

/-- A standard Gaussian variable is conditionally `1`-sub-Gaussian given the trivial
σ-algebra. -/
theorem hasCondSubgaussianMGF_bot_id_gaussianReal :
    HasCondSubgaussianMGF (⊥ : MeasurableSpace ℝ) bot_le id 1 (gaussianReal 0 1) := by
  refine Kernel.HasSubgaussianMGF.of_rat (fun t ↦ ?_) (fun q ↦ ?_)
  · rw [condExpKernel_comp_trim]
    exact integrable_exp_mul_gaussianReal t
  · have h := condExp_ae_eq_trim_integral_condExpKernel (μ := gaussianReal 0 1) bot_le
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (q : ℝ))
    filter_upwards [h] with ω hω
    have hb : (gaussianReal 0 1)[fun x ↦ exp ((q : ℝ) * x) | ⊥] ω =
        ∫ x, exp ((q : ℝ) * x) ∂gaussianReal 0 1 := by
      rw [condExp_bot]
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))) (q : ℝ)
    simp only [mgf, id_eq] at hm ⊢
    rw [← hω, hb, hm]
    simp

/-- The filtration on `ℝ` that is trivial at time `0` and Borel from time `1` on. -/
noncomputable def expMixtureOneStepFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ℝ) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]

/-- The increments `X_1 = ω` and `X_n = 0` for `n ≠ 1` on `ℝ`. -/
noncomputable def expMixtureOneStepIncrement : ℕ → ℝ → ℝ := fun n ω ↦ if n = 1 then ω else 0

theorem stronglyAdapted_expMixtureOneStepIncrement :
    StronglyAdapted expMixtureOneStepFiltration expMixtureOneStepIncrement := by
  intro n
  by_cases hn : n = 1
  · subst hn
    have hX : expMixtureOneStepIncrement 1 = id := by
      funext ω
      simp [expMixtureOneStepIncrement]
    rw [hX]
    change StronglyMeasurable[(inferInstance : MeasurableSpace ℝ)] id
    exact measurable_id.stronglyMeasurable
  · have hX : expMixtureOneStepIncrement n = fun _ ↦ 0 := by
      funext ω
      simp [expMixtureOneStepIncrement, hn]
    rw [hX]
    exact stronglyMeasurable_const

theorem hasCondSubgaussianMGF_expMixtureOneStepIncrement (i : ℕ) :
    HasCondSubgaussianMGF (expMixtureOneStepFiltration i) (expMixtureOneStepFiltration.le i)
      (expMixtureOneStepIncrement (i + 1)) 1 (gaussianReal 0 1) := by
  rcases i with _ | i
  · have hX : expMixtureOneStepIncrement (0 + 1) = id := by
      funext ω
      simp [expMixtureOneStepIncrement]
    rw [hX]
    exact hasCondSubgaussianMGF_bot_id_gaussianReal
  · have hX : expMixtureOneStepIncrement (i + 1 + 1) = fun _ ↦ 0 := by
      funext ω
      simp [expMixtureOneStepIncrement]
    rw [hX]
    exact hasCondSubgaussianMGF_zero_one _

/-- The partial sums of these increments are `S_0 = 0` and `S_n = ω` for `n ≥ 1`. -/
example (ω : ℝ) : ∑ i ∈ range 3, expMixtureOneStepIncrement (i + 1) ω = ω := by
  simp [expMixtureOneStepIncrement]

/-- At time `1` the one-step filtration is the Borel σ-algebra, given which the zero increment
`X_2` is conditionally `1`-sub-Gaussian. -/
example : HasCondSubgaussianMGF (expMixtureOneStepFiltration 1) (expMixtureOneStepFiltration.le 1)
    (expMixtureOneStepIncrement 2) 1 (gaussianReal 0 1) := by
  have hX : expMixtureOneStepIncrement 2 = fun _ ↦ 0 := by
    funext ω
    simp [expMixtureOneStepIncrement]
  rw [hX]
  exact hasCondSubgaussianMGF_zero_one _

/-- Along them the mixture over `N(0, 1)` is a supermartingale. -/
theorem supermartingale_expTiltMixture_oneStep :
    Supermartingale (fun (n : ℕ) ω ↦ expTiltMixture (gaussianReal 0 1) n
      (∑ i ∈ range n, expMixtureOneStepIncrement (i + 1) ω)) expMixtureOneStepFiltration
      (gaussianReal 0 1) :=
  supermartingale_expTiltMixture (gaussianReal 0 1) stronglyAdapted_expMixtureOneStepIncrement
    hasCondSubgaussianMGF_expMixtureOneStepIncrement

/-- Ville's maximal inequality for this mixture: `a · P(∃ n, a ≤ M_n) ≤ 1` for `a > 0`. -/
example {a : ℝ} (ha : 0 < a) :
    a * (gaussianReal 0 1).real {ω | ∃ n : ℕ, a ≤ expTiltMixture (gaussianReal 0 1) n
      (∑ i ∈ range n, expMixtureOneStepIncrement (i + 1) ω)} ≤ 1 := by
  have h := supermartingale_expTiltMixture_oneStep.ville_maximal_ineq
    (fun _ _ ↦ expTiltMixture_nonneg _ _ _) ha
  simpa using h

end OneGaussianStep

end MathlibExtTest.Probability.Statistics.Sequential.ExponentialMixture
