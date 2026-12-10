/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.StationaryCumulantsWanted
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Genetic variance under pure pleiotropy
-/

@[expose] public section

namespace WantedExt.Biology.GeneticVarianceWanted

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.StationaryCumulantsWanted
open scoped BigOperators NNReal ENNReal Topology BoundedContinuousFunction

/-- For a mutation effect `(x, z)`, the selection coefficient `1 - exp(-x)` corresponding to its
additive negative log-fitness `x`; it does not depend on the trait effect `z`. -/
noncomputable def selectionCoefficient (p : ℝ × ℝ) : ℝ :=
  1 - Real.exp (-p.1)

/-- The extended second moment of a real random variable. -/
noncomputable def secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P

/-- For a law `m` of mutation effects `(x, z)`, the persistence-weighted second moment
`∫ z² / s dm ∈ [0, ∞]` of the trait effect, where `s = 1 - exp(-x)` is the selection coefficient and
`1/s` the persistence; points with `s ≤ 0` (that is `x ≤ 0`) contribute `0`. -/
noncomputable def weightedSecondMoment (m : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (p.2 ^ 2 / selectionCoefficient p) ∂m

/-- The harmonic mean `(∫ 1/s dm)⁻¹ ∈ [0, ∞]` of the selection coefficient `s = 1 - exp(-x)` under a
law `m` of mutation effects `(x, z)`; points with `s ≤ 0` (that is `x ≤ 0`) contribute `0` to the
inverse moment `∫ 1/s dm`, an infinite inverse moment gives `0` and a zero one gives `∞`. -/
noncomputable def harmonicSelection (m : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂m)⁻¹

/-- The variance of the sum of two independent haplotypes with law `F`. -/
noncomputable def diploidVariance (F : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  evariance (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 + p.2.2) (F.prod F)

/-- The limiting genetic variance, defined as the supremum of twice the
finite-generation haplotype variance, whether or not a weak limit law exists. -/
noncomputable def geneticVariance (f : ℕ → Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ τ : ℕ, 2 * evariance (fun p => p.2) (f τ)

/-- The law of the sum of a Poisson number of independent mutation effects. -/
noncomputable def compoundMutation (m : Measure (ℝ × ℝ)) (ν : ℝ≥0) :
    Measure (ℝ × ℝ) :=
  Measure.sum (fun j : ℕ => poissonMeasure ν {j} •
    (Measure.pi (fun _ : Fin j => m)).map (fun q => ∑ i : Fin j, q i))

/-- **Under pure pleiotropy the limiting genetic variance is 2 * ν * E_m[Z²/S].**
Mutation effects `(X, Z)` have probability law `m`, with `X > 0` and symmetry
under `Z ↦ -Z`. Selection acts on negative log-fitness alone, and each generation
adds an independent Poisson number of independent mutation effects. The laws `f`
start from an isogenic population and obey these measure-level dynamics, without
requiring an MGF domain or a weak limiting probability law.

The mutation mean `ν = n * μ` is strictly positive, as needed for the finiteness
equivalences. Each generation has a symmetric trait law, with mean zero whenever
integrable. Its diploid variance is twice its haplotype variance. These variances
increase and converge in the extended nonnegative reals to `geneticVariance f`,
which equals `2 * ν * E_m[Z²/S]`, where `S = 1 - exp(-X)`, and is finite exactly
when the persistence-weighted second moment is finite.

Independence of `S` and `Z` gives the harmonic-mean formula, including infinite
moments. For a positive finite mutation trait second moment, variance is finite
exactly when the harmonic mean is positive; a zero harmonic mean gives infinite
variance without any weak-limit assumption. A joint realization `(X, Z, U)` with
mutation marginal `m`, `U` independent of `S`, finite `E[U²]`, and
`|Z| ≤ k * sqrt(S) * |U|` gives the finite bound `2 * ν * k² * E[U²]`.
If `E_m[Z²]` is finite, this domination is needed only on `S < ε`, for some
`ε > 0`, giving the bound `2 * ν * (k² * E[U²] + E_m[Z²] / ε)`.

When the haplotype laws do converge weakly to a probability law, its diploid
variance equals this limit of generation variances, with the same symmetry and
zero-mean interpretation. If its trait MGF is finite in a neighbourhood of zero,
the second cumulant is the prerequisite's mixed CGF derivative `(0, 2)` and the
real-valued mutation-moment formula applies.

The source states the stationary identity (A 15), the independent case (A16) and the bound
(A17)–(A18) for a stationary law. It does not prove the generation-wise statements, the monotone
convergence of the variances, the localized bound `2 * ν * (k² * E[U²] + E_m[Z²] / ε)` or the
weak-limit statements; it states the harmonic-mean equivalence without the condition
`0 < E_m[Z²] < ∞` and the localization without `E_m[Z²] < ∞`, and prints (A18) as
`V_G = E_m[Z²/S] ≤ k² E[U²]`, without the factor `2 * ν`.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation
on quantitative traits", Philosophical Transactions of the Royal Society B
360 (2005), 1411–1425, Appendix A(a)(i), equations A15–A18,
https://doi.org/10.1098/rstb.2005.1667. -/
theorem_wanted genetic_variance_pure_pleiotropy
    (m : Measure (ℝ × ℝ)) [IsProbabilityMeasure m]
    (ν : ℝ≥0) (hν : 0 < ν)
    (hmutation_pos : ∀ᵐ p ∂m, 0 < p.1)
    (hsymmetric : m.map (fun p => (p.1, -p.2)) = m)
    (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ τ : ℕ, IsProbabilityMeasure (f τ))
    (hpopulation_nonneg : ∀ τ : ℕ, ∀ᵐ p ∂f τ, 0 ≤ p.1)
    (hisogenic : f 0 = Measure.dirac (0, 0))
    (hevolution : ∀ τ : ℕ, f (τ + 1) =
      (((f τ).tilted (fun p => -p.1)).prod (compoundMutation m ν)).map
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2)) :
    (∀ τ : ℕ,
      (f τ).map (fun p => (p.1, -p.2)) = f τ ∧
      (Integrable (fun p => p.2) (f τ) → ∫ p, p.2 ∂f τ = 0) ∧
      evariance (fun p => p.2) (f τ) = secondMoment (f τ) (fun p => p.2) ∧
      diploidVariance (f τ) = 2 * evariance (fun p => p.2) (f τ)) ∧
    Monotone (fun τ : ℕ => evariance (fun p => p.2) (f τ)) ∧
    Monotone (fun τ : ℕ => diploidVariance (f τ)) ∧
    Tendsto (fun τ : ℕ => diploidVariance (f τ)) atTop (𝓝 (geneticVariance f)) ∧
    geneticVariance f = 2 * (⨆ τ : ℕ, evariance (fun p => p.2) (f τ)) ∧
    geneticVariance f = 2 * (ν : ℝ≥0∞) * weightedSecondMoment m ∧
    (geneticVariance f < ⊤ ↔ weightedSecondMoment m < ⊤) ∧
    (IndepFun selectionCoefficient (fun p => p.2) m →
      weightedSecondMoment m = secondMoment m (fun p => p.2) *
        (∫⁻ p, ENNReal.ofReal (1 / selectionCoefficient p) ∂m) ∧
      geneticVariance f =
        (2 * (ν : ℝ≥0∞) / harmonicSelection m) * secondMoment m (fun p => p.2) ∧
      (0 < secondMoment m (fun p => p.2) → secondMoment m (fun p => p.2) < ⊤ →
        (geneticVariance f < ⊤ ↔ 0 < harmonicSelection m) ∧
        (harmonicSelection m = 0 → geneticVariance f = ⊤))) ∧
    (∀ (η : Measure ((ℝ × ℝ) × ℝ)) (k : ℝ),
      IsProbabilityMeasure η → η.map Prod.fst = m → 0 ≤ k →
      IndepFun (fun q => selectionCoefficient q.1) (fun q => q.2) η →
      secondMoment η (fun q => q.2) < ⊤ →
      (∀ᵐ q ∂η, |q.1.2| ≤ k * Real.sqrt (selectionCoefficient q.1) * |q.2|) →
      geneticVariance f ≤
        2 * (ν : ℝ≥0∞) * ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) ∧
      2 * (ν : ℝ≥0∞) * ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) < ⊤) ∧
    (∀ (η : Measure ((ℝ × ℝ) × ℝ)) (k ε : ℝ),
      IsProbabilityMeasure η → η.map Prod.fst = m → 0 ≤ k → 0 < ε →
      IndepFun (fun q => selectionCoefficient q.1) (fun q => q.2) η →
      secondMoment η (fun q => q.2) < ⊤ → secondMoment m (fun p => p.2) < ⊤ →
      (∀ᵐ q ∂η, selectionCoefficient q.1 < ε →
        |q.1.2| ≤ k * Real.sqrt (selectionCoefficient q.1) * |q.2|) →
      geneticVariance f ≤ 2 * (ν : ℝ≥0∞) *
        (ENNReal.ofReal (k ^ 2) * secondMoment η (fun q => q.2) +
          secondMoment m (fun p => p.2) / ENNReal.ofReal ε) ∧
      geneticVariance f < ⊤) ∧
    (∀ fLimit : Measure (ℝ × ℝ), IsProbabilityMeasure fLimit →
      (∀ g : (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun τ : ℕ => ∫ p, g p ∂f τ) atTop (𝓝 (∫ p, g p ∂fLimit))) →
      fLimit.map (fun p => (p.1, -p.2)) = fLimit ∧
      (Integrable (fun p => p.2) fLimit → ∫ p, p.2 ∂fLimit = 0) ∧
      evariance (fun p => p.2) fLimit = secondMoment fLimit (fun p => p.2) ∧
      diploidVariance fLimit = 2 * evariance (fun p => p.2) fLimit ∧
      evariance (fun p => p.2) fLimit = (ν : ℝ≥0∞) * weightedSecondMoment m ∧
      diploidVariance fLimit = geneticVariance f ∧
      ((∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Set.Ioo (-δ) δ,
          Integrable (fun p => Real.exp (v * p.2)) fLimit) →
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2 =
            variance (fun p => p.2) fLimit ∧
        mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2 =
            (ν : ℝ) * ∫ p, p.2 ^ 2 / selectionCoefficient p ∂m ∧
        geneticVariance f = 2 * ENNReal.ofReal (mixedDerivativeAtZero
          (fun u v => cgf (fun p => u * p.1 + v * p.2) fLimit 1) 0 2)))

end WantedExt.Biology.GeneticVarianceWanted
