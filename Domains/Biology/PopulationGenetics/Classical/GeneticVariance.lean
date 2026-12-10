/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Mutation effects and genetic variance

For laws of mutation effects `(x, z)` on negative log-fitness and a trait: the selection
coefficient, the persistence-weighted second moment and harmonic mean of the selection
coefficient, the diploid and limiting genetic variances, and the law of a Poisson number of
independent mutation effects.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on quantitative
traits", Philosophical Transactions of the Royal Society B 360 (2005), 1411–1425, Appendix A(a)(i).
-/

@[expose] public section

namespace WantedExt.Biology.GeneticVarianceWanted

open MeasureTheory ProbabilityTheory Filter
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

end WantedExt.Biology.GeneticVarianceWanted
