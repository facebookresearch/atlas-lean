/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

@[expose] public section

namespace WantedExt.Biology.MultiSigmoidalLogisticWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ProbabilityTheory

/-- The polynomial with coefficients indexed from `1` through `p`, and no constant term. -/
noncomputable def growthPolynomial (p : ℕ) (β : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.Icc 1 p, Polynomial.monomial i (β i)

/-- Per-capita growth in the multi-sigmoidal logistic equation. -/
noncomputable def growthRate (Q : Polynomial ℝ) (η t : ℝ) : ℝ :=
  Q.derivative.eval t * Real.exp (-Q.eval t) / (η + Real.exp (-Q.eval t))

/-- The explicit curve with size `l₀` at time `t₀`. -/
noncomputable def curve (Q : Polynomial ℝ) (η t₀ l₀ t : ℝ) : ℝ :=
  l₀ * (η + Real.exp (-Q.eval t₀)) / (η + Real.exp (-Q.eval t))

/-- Positive, locally integrable per-capita birth and death rates on nonnegative times. -/
def AdmissibleRates (birth death : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), 0 < birth t ∧ 0 < death t) ∧
    LocallyIntegrableOn birth (Set.Ici 0) volume ∧
    LocallyIntegrableOn death (Set.Ici 0) volume

/-- Markov transition kernels between two times on the population state space `ℕ`. -/
abbrev TransitionFamily := ℝ → ℝ → Kernel ℕ ℕ

/-- The forward equation at population size `k`, with linear rates `k * birth t` and
`k * death t`. Natural subtraction makes the birth influx at `k = 0` equal to zero. -/
noncomputable def forwardRate (K : TransitionFamily) (birth death : ℝ → ℝ)
    (s t : ℝ) (n k : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * birth t * (K s t n).real {k - 1} +
    ((k + 1 : ℕ) : ℝ) * death t * (K s t n).real {k + 1} -
    (k : ℝ) * (birth t + death t) * (K s t n).real {k}

/-- The transition-law description of a conservative linear birth–death process:
probability kernels, identity at equal times, Chapman–Kolmogorov, finite first moments,
and the integrated Kolmogorov forward equations. This specifies the stochastic transition
laws independently of the equation for their mean; no sample-path construction is asserted. -/
def IsLinearBirthDeath (K : TransitionFamily) (birth death : ℝ → ℝ) : Prop :=
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → IsMarkovKernel (K s t)) ∧
    (∀ s : ℝ, 0 ≤ s → K s s = Kernel.id) ∧
    (∀ s u t : ℝ, 0 ≤ s → s ≤ u → u ≤ t → K s t = K u t ∘ₖ K s u) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ n : ℕ,
      Integrable (fun k : ℕ => (k : ℝ)) (K s t n)) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ n k : ℕ,
      ContinuousOn (fun t => (K s t n).real {k}) (Set.Ici s)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ n k : ℕ,
      IntervalIntegrable (fun u => forwardRate K birth death s u n k) volume s t ∧
        (K s t n).real {k} = (if n = k then 1 else 0) +
          ∫ u in s..t, forwardRate K birth death s u n k)

/-- Conditional mean at time `t` for the transition law started in state `n₀` at time `0`. -/
noncomputable def conditionalMean (K : TransitionFamily) (n₀ : ℕ) (t : ℝ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂K 0 t n₀

/-- **Multi-sigmoidal logistic growth and its linear birth–death representation.**
For a polynomial of positive degree with positive highest coefficient and zero constant
term, and positive `η` and initial size, the explicit curve solves the initial-value problem
uniquely and tends to its initial-size-dependent carrying capacity. Degree one gives a
scaled classical sigmoid. A linear birth–death process started from `n₀ ≥ 1` has this curve
as its conditional mean exactly when its net per-capita rate is `growthRate`. Every positive,
locally integrable split of that rate admits such stochastic transition laws.

The pointwise mean ODE asserted in the source's characterization is an explicit hypothesis
`hmeanODE`, with a right derivative at time zero. Local integrability alone determines rates
only almost everywhere and does not imply this pointwise ODE. Thus the pointwise equivalence
is stated for transition laws satisfying that additional, explicit mean-ODE condition;
it is not asserted for arbitrary versions of merely locally integrable rates.
Finite first moments are explicit in `IsLinearBirthDeath` so the conditional mean is finite.

Source: A. Di Crescenzo, P. Paraggio, P. Román-Román and F. Torres-Ruiz,
"Applications of the multi-sigmoidal deterministic and stochastic logistic models for plant
dynamics", Applied Mathematical Modelling 92 (2021), 884–904,
https://doi.org/10.1016/j.apm.2020.11.046; preprint arXiv:2401.15727,
https://doi.org/10.48550/arXiv.2401.15727, multi-sigmoidal equation and linear birth–death
mean characterization. -/
public theorem_wanted curve_and_birthDeath_mean (p : ℕ) (β : ℕ → ℝ) (η t₀ l₀ : ℝ)
    (hp : 1 ≤ p) (hβ : 0 < β p) (hη : 0 < η) (hl₀ : 0 < l₀)
    (birth death : ℝ → ℝ) (hrates : AdmissibleRates birth death)
    (K : TransitionFamily) (hK : IsLinearBirthDeath K birth death)
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hmeanODE : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (conditionalMean K n₀)
        ((birth t - death t) * conditionalMean K n₀ t) (Set.Ici 0) t) :
    let Q := growthPolynomial p β
    curve Q η t₀ l₀ t₀ = l₀ ∧
    (∀ t : ℝ, 0 < curve Q η t₀ l₀ t ∧
      HasDerivAt (curve Q η t₀ l₀) (growthRate Q η t * curve Q η t₀ l₀ t) t) ∧
    (∀ f : ℝ → ℝ, f t₀ = l₀ →
      (∀ t : ℝ, HasDerivAt f (growthRate Q η t * f t) t) →
      f = curve Q η t₀ l₀) ∧
    Tendsto (curve Q η t₀ l₀) atTop
      (𝓝 (l₀ * (η + Real.exp (-Q.eval t₀)) / η)) ∧
    (p = 1 → ∀ t : ℝ, curve Q η t₀ l₀ t =
      (l₀ * (η + Real.exp (-Q.eval t₀)) / η) *
        Real.sigmoid (β 1 * t + Real.log η)) ∧
    conditionalMean K n₀ 0 = (n₀ : ℝ) ∧
    ((∀ t ∈ Set.Ici (0 : ℝ), conditionalMean K n₀ t = curve Q η 0 n₀ t) ↔
      ∀ t ∈ Set.Ici (0 : ℝ), birth t - death t = growthRate Q η t) ∧
    (∀ birth' death' : ℝ → ℝ, AdmissibleRates birth' death' →
      (∀ t ∈ Set.Ici (0 : ℝ), birth' t - death' t = growthRate Q η t) →
      ∃ K' : TransitionFamily, IsLinearBirthDeath K' birth' death' ∧
        ∀ t ∈ Set.Ici (0 : ℝ), conditionalMean K' n₀ t = curve Q η 0 n₀ t)

end WantedExt.Biology.MultiSigmoidalLogisticWanted
