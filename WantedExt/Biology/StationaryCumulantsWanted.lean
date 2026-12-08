/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary cumulants under pure pleiotropy

Selection acts on additive negative log-fitness; the additive trait is neutral.
-/

@[expose] public section

namespace WantedExt.Biology.StationaryCumulantsWanted

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

/-- The joint MGF of negative log-fitness and trait, using Mathlib's MGF
of the linear projection `(x, z) ↦ u * x + v * z` at parameter one. -/
noncomputable def jointMGF (m : Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
  mgf (fun p => u * p.1 + v * p.2) m 1

/-- The mixed derivative `∂ᵤᵃ ∂ᵥᵇ g(0, 0)`, including either zero order. -/
noncomputable def mixedDerivativeAtZero (g : ℝ → ℝ → ℝ) (a b : ℕ) : ℝ :=
  iteratedDeriv a (fun u => iteratedDeriv b (g u) 0) 0

/-- The age-`i` term M_m(u − i, v) − M_m(−i, 0), where M_m is the joint MGF of the mutation law m
(the contribution of mutations of age i to the stationary log-MGF, before multiplying by the
Poisson mutation mean). -/
noncomputable def mutationMGFTerm (m : Measure (ℝ × ℝ)) (i : ℕ) (u v : ℝ) : ℝ :=
  jointMGF m (u - (i : ℝ)) v - jointMGF m (-(i : ℝ)) 0

/-- The function (x, z) ↦ exp(−i x)(exp(u x + v z) − 1) of a mutation effect, the integrand of
the age-i term in equation A7 of Johnson and Barton (2005). -/
noncomputable def mutationKernel (i : ℕ) (p : ℝ × ℝ) (u v : ℝ) : ℝ :=
  Real.exp (-(i : ℝ) * p.1) * (Real.exp (u * p.1 + v * p.2) - 1)

/-- Explicit regularity for the mixed order `(a, b)`: differentiation commutes
with the age sum and each mutation integral, and the differentiated kernels are
integrable with summable integrals of their norms. The last two conditions justify
interchanging the age sum and mutation integral via `MeasureTheory.integral_tsum`. -/
def HasCumulantInterchanges (m : Measure (ℝ × ℝ)) (a b : ℕ) : Prop :=
  mixedDerivativeAtZero (fun u v => ∑' i : ℕ, mutationMGFTerm m i u v) a b =
    ∑' i : ℕ, mixedDerivativeAtZero (mutationMGFTerm m i) a b ∧
  (∀ i : ℕ, mixedDerivativeAtZero (mutationMGFTerm m i) a b =
    ∫ p, mixedDerivativeAtZero (mutationKernel i p) a b ∂m) ∧
  (∀ i : ℕ, Integrable (fun p => mixedDerivativeAtZero (mutationKernel i p) a b) m) ∧
  Summable (fun i : ℕ => ∫ p, ‖mixedDerivativeAtZero (mutationKernel i p) a b‖ ∂m)

/-- **Stationary MGF and mixed cumulants under pure pleiotropy.**
An infinite population has haplotype law `f τ` after `τ` generations, initially
concentrated at `(0, 0)`. Negative log-fitness and the neutral trait are additive.
Mutation effects have probability law `m`, with strictly positive negative log-fitness.
The nonnegative Poisson mean `ν` represents `n * μ`. The MGF recurrence expresses
selection reweighting by `exp(-x)`, followed by addition of independent effects with
an independent Poisson mutation count; the selection factor does not depend on the trait.

On an open MGF domain `D` containing the origin and closed under `u ↦ u - 1`,
assume exponential integrability for the mutation and population laws and summability
of the age contributions. These make explicit the finiteness required for the page's
stationary MGF, without asserting convergence where it diverges. There is a limiting
probability law `fLimit`, supported on nonnegative negative log-fitness, with
`M_fLimit(u,v) = exp(ν * ∑ᵢ (M_m(u-i,v) - M_m(-i,0)))`, and the population MGFs
converge to it on `D`.

For every natural mixed order `(a, b) ≠ (0, 0)`, when the persistence-weighted moment
is integrable and `HasCumulantInterchanges m a b` holds, the actual mixed derivative
of the stationary CGF is `ν * E_m[X^a * Z^b / (1 - exp(-X))]`.
Thus all such cumulants are mutation moments weighted by persistence `1/S`.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on
quantitative traits", Philosophical Transactions of the Royal Society B 360 (2005),
1411–1425, Appendix A(a), equations A1–A11,
https://doi.org/10.1098/rstb.2005.1667. -/
theorem_wanted stationary_cumulants_pure_pleiotropy
    (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ τ : ℕ, IsProbabilityMeasure (f τ))
    (hmutation_pos : ∀ᵐ p ∂m, 0 < p.1)
    (hpopulation_nonneg : ∀ τ : ℕ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
    (hisogenic : f 0 = Measure.dirac (0, 0))
    (D : Set (ℝ × ℝ)) (hDopen : IsOpen D) (hDzero : (0, 0) ∈ D)
    (hDshift : ∀ p ∈ D, (p.1 - 1, p.2) ∈ D)
    (hmutation_integrable : ∀ p ∈ D,
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) m)
    (hpopulation_integrable : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) (f τ))
    (hevolution : ∀ (τ : ℕ) (p : ℝ × ℝ), p ∈ D →
      jointMGF (f (τ + 1)) p.1 p.2 =
        jointMGF (f τ) (p.1 - 1) p.2 / jointMGF (f τ) (-1) 0 *
          Real.exp ((ν : ℝ) * (jointMGF m p.1 p.2 - 1)))
    (hsummable : ∀ p ∈ D, Summable (fun i : ℕ => mutationMGFTerm m i p.1 p.2)) :
    ∃ fLimit : Measure (ℝ × ℝ), IsProbabilityMeasure fLimit ∧
      (∀ᵐ p ∂fLimit, 0 ≤ p.1) ∧
      (∀ p ∈ D, Integrable (fun q => Real.exp (p.1 * q.1 + p.2 * q.2)) fLimit) ∧
      (∀ p ∈ D,
        jointMGF fLimit p.1 p.2 =
          Real.exp ((ν : ℝ) * ∑' i : ℕ, mutationMGFTerm m i p.1 p.2) ∧
        Tendsto (fun τ : ℕ => jointMGF (f τ) p.1 p.2) atTop
          (𝓝 (jointMGF fLimit p.1 p.2))) ∧
      (∀ a b : ℕ, (a, b) ≠ (0, 0) →
        Integrable (fun p => p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1))) m →
        HasCumulantInterchanges m a b →
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) a b =
          (ν : ℝ) * ∫ p, p.1 ^ a * p.2 ^ b / (1 - Real.exp (-p.1)) ∂m)

end WantedExt.Biology.StationaryCumulantsWanted
