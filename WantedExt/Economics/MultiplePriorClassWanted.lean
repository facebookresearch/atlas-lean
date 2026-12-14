/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Defs

/-!
# Set-identified models and the multiple-prior class

A set-identified model in the sense of Giacomini and Kitagawa: a sample space, structural
parameters `θ ∈ Θ ⊆ ℝ^d`, a reduced-form map `g` whose fibres are the classes of observationally
equivalent parameters, and a parameter of interest `η = h(θ) ∈ H ⊆ ℝ^k`. The file defines the
identified sets, the prior of `φ` induced by a prior of `θ`, the posterior of `φ`, the class of
conditional priors supported on the identified sets (the multiple-prior class), the class of
posteriors of `η` it generates, and the posterior lower and upper probabilities, and states their
conjugacy. Conditional priors of `θ` given `φ` are represented by Markov kernels from `Φ` to `Θ`.

## References

* R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models",
  Econometrica 89(4), 1519–1556 (2021), §2.1–§2.3, https://doi.org/10.3982/ECTA16773.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Economics.MultiplePriorClassWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

structure SetIdentifiedModel (d k : ℕ) (𝒴 Φ : Type*) [MeasurableSpace 𝒴] [MeasurableSpace Φ]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (H : Set (EuclideanSpace ℝ (Fin k))) where
  standardBorelSpace_sample : StandardBorelSpace 𝒴
  standardBorelSpace_parameter : StandardBorelSpace Θ
  baseMeasure : Measure 𝒴
  sigmaFinite_baseMeasure : SigmaFinite baseMeasure
  density : 𝒴 → Θ → ℝ≥0∞
  measurable_density : ∀ θ, Measurable fun y => density y θ
  lintegral_density : ∀ θ, ∫⁻ y, density y θ ∂baseMeasure = 1
  reducedForm : Θ → Φ
  measurable_reducedForm : Measurable reducedForm
  reducedForm_eq_iff : ∀ θ θ', reducedForm θ = reducedForm θ' ↔ ∀ y, density y θ = density y θ'
  reducedDensity : 𝒴 → Φ → ℝ≥0∞
  measurable_reducedDensity : ∀ y, Measurable (reducedDensity y)
  density_eq : ∀ y θ, density y θ = reducedDensity y (reducedForm θ)
  interest : Θ → H
  measurable_interest : Measurable interest

variable {d k : ℕ} {𝒴 Φ : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Φ]
  {Θ : Set (EuclideanSpace ℝ (Fin d))} {H : Set (EuclideanSpace ℝ (Fin k))}

namespace SetIdentifiedModel

variable (M : SetIdentifiedModel d k 𝒴 Φ Θ H)

def identifiedSet (φ : Φ) : Set Θ :=
  M.reducedForm ⁻¹' {φ}

def identifiedSetOfInterest (φ : Φ) : Set H :=
  M.interest '' M.identifiedSet φ

def IsPointIdentifiedAt (φ : Φ) : Prop :=
  ∃ η, M.identifiedSetOfInterest φ = {η}

def IsSetIdentifiedAt (φ : Φ) : Prop :=
  ¬ M.IsPointIdentifiedAt φ

def inducedPrior (πθ : Measure Θ) : Measure Φ :=
  πθ.map M.reducedForm

/-- The posterior of the reduced-form parameter `φ` given the sample `y`: the measure on `Φ` with
density `p̂(y | φ) / Z` with respect to the prior `π_φ`, where `Z = ∫ p̂(y | φ') dπ_φ(φ')` and
`p̂ = M.reducedDensity`. Densities and `Z` take values in `[0, ∞]`, with `x / ∞ = 0`, `x / 0 = ∞`
for `x ≠ 0` and `0 / 0 = 0`. For `0 < Z < ∞` this is Bayes' formula for the posterior of `φ`.

Source: R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models",
Econometrica 89(4), 1519–1556 (2021), §2.2, after (2.2), p. 1523, for `π_{φ|Y}` as the posterior
of `φ`, https://doi.org/10.3982/ECTA16773. The density
`p̂(Y | φ) / ∫ p̂(Y | φ') dπ_φ(φ')` with respect to `π_φ`, for `0 < ∫ p̂(Y | φ') dπ_φ(φ') < ∞`,
is Bayes' formula; the source gives no formula for the posterior. -/
def posteriorReducedForm (πφ : Measure Φ) (y : 𝒴) : Measure Φ :=
  πφ.withDensity fun φ => M.reducedDensity y φ / ∫⁻ φ', M.reducedDensity y φ' ∂πφ

end SetIdentifiedModel

structure ReducedFormPrior (M : SetIdentifiedModel d k 𝒴 Φ Θ H) where
  measure : Measure Φ
  isProbabilityMeasure : IsProbabilityMeasure measure
  measurableSet_range : MeasurableSet (Set.range M.reducedForm)
  measure_range : measure (Set.range M.reducedForm) = 1

namespace SetIdentifiedModel

variable (M : SetIdentifiedModel d k 𝒴 Φ Θ H)

/-- The multiple-prior class of a set-identified model `M` for a reduced-form prior `π_φ`: the
Markov kernels `κ` from `Φ` to `Θ` with `κ(φ)(IS_θ(φ)) = 1` for `π_φ`-almost every `φ`, where
`IS_θ(φ) = {θ ∈ Θ : g(θ) = φ}` is the identified set of `θ`. The source's conditional priors
`π_{θ|φ}` are represented by Markov kernels.

In `M`, the sample space `𝒴` and `Θ ⊆ ℝ^d` are standard Borel, `Θ` and `H ⊆ ℝ^k` carry the
σ-algebras induced from the Borel σ-algebras, and for every `θ` the sample has a probability
density `p(· | θ)` with respect to a σ-finite measure on `𝒴`. The reduced-form map `g : Θ → Φ`
is measurable, with `g(θ) = g(θ')` exactly when `p(y | θ) = p(y | θ')` for every `y`; there is
`p̂` with `p̂(y | ·)` measurable and `p(y | θ) = p̂(y | g(θ))` for all `y` and `θ`; and the map
`h : Θ → H` to the parameter of interest is measurable. The prior `π_φ` is a probability measure
on `Φ` with `π_φ(g(Θ)) = 1`, and `g(Θ)` is assumed measurable; the source writes
`π_φ(g(Θ)) = 1` without that assumption.

Source: R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models",
Econometrica 89(4), 1519–1556 (2021), §2.1, Definition 1, pp. 1522–1523; §2.2, footnote 4 and
Definition 2, (2.3), pp. 1523–1524, https://doi.org/10.3982/ECTA16773. -/
def multiplePriorClass (πφ : ReducedFormPrior M) : Set (Kernel Φ Θ) :=
  {κ | IsMarkovKernel κ ∧ ∀ᵐ φ ∂πφ.measure, κ φ (M.identifiedSet φ) = 1}

def posteriorClass (πφ : ReducedFormPrior M) (y : 𝒴) : Set (Measure H) :=
  {ν | ∃ κ ∈ M.multiplePriorClass πφ,
    ν = ((M.posteriorReducedForm πφ.measure y).bind κ).map M.interest}

def lowerProbability (πφ : ReducedFormPrior M) (y : 𝒴) (D : Set H) : ℝ≥0∞ :=
  ⨅ ν ∈ M.posteriorClass πφ y, ν D

def upperProbability (πφ : ReducedFormPrior M) (y : 𝒴) (D : Set H) : ℝ≥0∞ :=
  ⨆ ν ∈ M.posteriorClass πφ y, ν D

/-- Conjugacy of the posterior lower and upper probabilities of a set-identified model `M`: let
`Z = ∫ p̂(y | φ) dπ_φ(φ)` with `0 < Z < ∞`, and suppose the class of posteriors of `η` is
nonempty. Then for every measurable `D ⊆ H`, the posterior lower probability of `D` equals `1`
minus the posterior upper probability of `H \ D`. The class of posteriors of `η` consists of the
measures `D ↦ ∫ κ(φ)(h⁻¹(D)) dπ_{φ|y}(φ)` for `κ` in the multiple-prior class, with `π_{φ|y}` the
posterior of `φ`; the lower and upper probabilities of `D` are the infimum and the supremum of
`ν(D)` over that class.

Source: R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models",
Econometrica 89(4), 1519–1556 (2021), §2.3, (2.4) and the conjugate property after it, p. 1524,
https://doi.org/10.3982/ECTA16773. The source writes the lower and upper probabilities as maps
into `[0, 1]`, which presupposes a nonempty class of posteriors. -/
theorem_wanted lowerProbability_eq_one_sub_upperProbability_compl
    (πφ : ReducedFormPrior M) (y : 𝒴)
    (hpos : 0 < ∫⁻ φ, M.reducedDensity y φ ∂πφ.measure)
    (hfin : ∫⁻ φ, M.reducedDensity y φ ∂πφ.measure < ∞)
    (hne : (M.posteriorClass πφ y).Nonempty) {D : Set H} (hD : MeasurableSet D) :
    M.lowerProbability πφ y D = 1 - M.upperProbability πφ y Dᶜ

end SetIdentifiedModel

end WantedExt.Economics.MultiplePriorClassWanted
