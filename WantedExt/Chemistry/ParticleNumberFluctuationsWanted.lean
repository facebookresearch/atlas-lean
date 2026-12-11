/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance

/-! # Particle-number fluctuations in the grand canonical ensemble -/

namespace WantedExt.Chemistry

open MeasureTheory ProbabilityTheory
open scoped ContDiff

/-- **Particle-number fluctuations and isothermal compressibility.** Fix volume `V > 0`,
temperature `T > 0`, and Boltzmann's constant `k > 0`, and write `β = 1 / (k * T)`. The
canonical partition coefficients satisfy `Q 0 = 1`, are nonnegative for positive particle
numbers, and are positive for at least one positive particle number. The grand partition
sum `Ξ(μ) = ∑ₙ exp (β * μ * n) * Q n` converges on a nonempty open interval `I` of chemical
potentials. Nonemptiness and the interval property specify the page's domain; the identities
at a point only need convergence on an open neighborhood of that point.

For `μ ∈ I`, the particle number has mass `exp (β * μ * N) * Q N / Ξ(μ)` at `N` and a finite
second moment. Write `m` for its mean and `varN` for its variance, and set pressure
`p = (k * T / V) * log Ξ` and density `n = m / V`. The derivative is with respect to chemical
potential, holding `k`, `T`, `V`, and `Q` fixed. Then `p' = n`, `m = V * p'`, and
`varN = E[N²] - m² = k * T * m'`. The density is differentiable, and the isothermal
compressibility is `κT = (1 / n) * (n' / p') = (1 / n²) * n'`. In particular,
`varN = m * n * k * T * κT`, or equivalently `varN / m² = k * T * κT / V`.
Moreover, `Ξ` is smooth on `I` and positive at every `μ ∈ I`, the mean is differentiable
at each such `μ`, and `n`, `varN`, and `κT` are strictly positive there.

For the classical ideal-gas coefficients `Q N = q₁ ^ N / N!` with `q₁ > 0`, the law is
Poisson with rate `q₁ * exp (β * μ)`. Then `varN = m` and `κT = 1 / (n * k * T)`.

Sources: M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles*, MIT
OpenCourseWare 8.333 (Fall 2013), Lecture 17, §V.D, Eqs. (V.52)–(V.54),
https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-17/;
D. Tong, *Statistical Physics*, §§2.2.4 and 5.1.3, https://www.damtp.cam.ac.uk/user/tong/statphys.html.
The sources give the fluctuation identities. They do not prove, for the general coefficient
hypotheses here, smoothness and positivity of `Ξ`, moment finiteness, or strict positivity of
`n`, `varN`, and `κT`. Tong §2.2.4 gives the ideal-gas grand partition function and
`varN = m`, but neither source proves the Poisson law or the ideal-gas formula
`κT = 1 / (n * k * T)`. -/
public theorem_wanted particleNumberFluctuations (V T k : ℝ) (hV : 0 < V) (hT : 0 < T)
    (hk : 0 < k) (Q : ℕ → ℝ) (hQzero : Q 0 = 1)
    (hQnonneg : ∀ N : ℕ, 0 < N → 0 ≤ Q N) (hQpos : ∃ N : ℕ, 0 < N ∧ 0 < Q N)
    (I : Set ℝ) (hI : IsOpen I) (_hInterval : I.OrdConnected) (_hNonempty : I.Nonempty)
    (hSum : ∀ μ ∈ I, Summable (fun N : ℕ => Real.exp ((1 / (k * T)) * μ * N) * Q N)) :
    let β : ℝ := 1 / (k * T)
    let weight (μ : ℝ) (N : ℕ) := Real.exp (β * μ * N) * Q N
    let Ξ (μ : ℝ) := ∑' N : ℕ, weight μ N
    let law (μ : ℝ) : Measure ℕ :=
      Measure.sum (fun N : ℕ => ENNReal.ofReal (weight μ N / Ξ μ) • Measure.dirac N)
    let count (N : ℕ) : ℝ := N
    let mean (μ : ℝ) := ∫ N, count N ∂law μ
    let varN (μ : ℝ) := ProbabilityTheory.variance count (law μ)
    let p (μ : ℝ) := k * T / V * Real.log (Ξ μ)
    let n (μ : ℝ) := mean μ / V
    let κT (μ : ℝ) := (1 / n μ) * (deriv n μ / deriv p μ)
    ContDiffOn ℝ ∞ Ξ I ∧ ∀ μ ∈ I,
      0 < Ξ μ ∧ IsProbabilityMeasure (law μ) ∧ MemLp count 2 (law μ) ∧
      (∀ N : ℕ, (law μ).real {N} = weight μ N / Ξ μ) ∧
      HasDerivAt p (n μ) μ ∧ mean μ = V * deriv p μ ∧
      DifferentiableAt ℝ mean μ ∧ DifferentiableAt ℝ n μ ∧
      varN μ = (∫ N, (count N) ^ 2 ∂law μ) - (mean μ) ^ 2 ∧
      varN μ = k * T * deriv mean μ ∧
      0 < n μ ∧ 0 < varN μ ∧ 0 < κT μ ∧
      κT μ = (1 / (n μ) ^ 2) * deriv n μ ∧
      varN μ = mean μ * n μ * k * T * κT μ ∧
      varN μ / (mean μ) ^ 2 = k * T * κT μ / V ∧
      ∀ q₁ : ℝ, 0 < q₁ → (∀ N : ℕ, Q N = q₁ ^ N / (N.factorial : ℝ)) →
        law μ = poissonMeasure (q₁ * Real.exp (β * μ)).toNNReal ∧
        varN μ = mean μ ∧ κT μ = 1 / (n μ * k * T)

end WantedExt.Chemistry
