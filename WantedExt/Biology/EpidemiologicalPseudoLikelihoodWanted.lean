/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.GeneticPseudoLikelihood
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.GeneticPseudoLikelihood
open scoped ENNReal

/-- `generationDensity w n` is the `(n + 1)`-fold discrete convolution of the
generation-time mass function `w`. A positive generation count `k` uses
`generationDensity w (k - 1)`. -/
noncomputable def generationDensity (w : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => w
  | n + 1 => fun d => ∑' e : ℤ, w e * generationDensity w n (d - e)

/-- The epidemiological factor; a case without a sampled ancestor contributes only its
infection-to-collection delay probability. -/
noncomputable def epidemiologicalFactor {ι : Type*} (α : ι → Option ι) (κ : ι → ℕ+)
    (t infection : ι → ℤ) (f w : ℤ → ℝ) (π : ℝ) (i : ι) : ℝ :=
  match α i with
  | none => f (t i - infection i)
  | some j => f (t i - infection i) *
      generationDensity w ((κ i : ℕ) - 1) (infection i - infection j) *
      (π * (1 - π) ^ ((κ i : ℕ) - 1))

/-- Combine the genetic and epidemiological factors. An unavailable genetic comparison is
omitted (factor `1`); a case without a sampled ancestor has only its collection-delay factor. -/
noncomputable def caseFactor {ι σ β : Type*} [Fintype ι] [Fintype σ] [DecidableEq β]
    (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β))
    (t infection : ι → ℤ) (f w : ℤ → ℝ) (μ π : ℝ) (i : ι) : ℝ :=
  match α i with
  | none => f (t i - infection i)
  | some _ => (geneticPseudoLikelihood α κ seq μ i).getD 1 *
      epidemiologicalFactor α κ t infection f w π i

/-- The full pseudo-likelihood of the observed sequences and integer collection dates,
evaluated at sampled ancestries, positive generation counts, integer infection dates and
mutation/sampling rates. -/
noncomputable def fullPseudoLikelihood {ι σ β : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq β] (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β))
    (t infection : ι → ℤ) (f w : ℤ → ℝ) (μ π : ℝ) : ℝ :=
  ∏ i, caseFactor α κ seq t infection f w μ π i

/-- The posterior obtained by weighting a joint prior by the pseudo-likelihood and dividing
by its evidence. A probability interpretation requires nonzero finite evidence. -/
noncomputable def jointPosterior {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ)
    (L : Θ → ℝ) : Measure Θ :=
  prior.withDensity fun θ => (∫⁻ η, ENNReal.ofReal (L η) ∂prior)⁻¹ * ENNReal.ofReal (L θ)

/-- **Epidemiological pseudo-likelihood with unobserved intermediate cases.** In a finite
sampled outbreak, `α θ i` is the closest sampled ancestor, `κ θ i ≥ 1` the number of infection
generations separating them, `t i` the integer collection date, and `infection θ i` the augmented
integer infection date. The parameter `θ` jointly indexes ancestries, generation counts,
infection dates, mutation probability `μ θ` and sampling probability `π θ`; `prior` is their
joint prior. The ancestry relation is a rooted tree, expressed by `hroot` and `htree`.

The source uses a discrete-time stochastic model. The delay distributions `f` and `w` are
nonnegative summable probability mass functions on `ℤ`, each with total mass `1` and zero mass
on negative delays. Their generation-time convolution is discrete:
`w^(1) = w` and `w^(n+1)(d) = ∑' e : ℤ, w e * w^(n)(d - e)`.
The helper `generationDensity w n` represents `w^(n+1)`, so `κ θ i` generations use
`generationDensity w (κ θ i - 1)`. With `0 < π θ ≤ 1`, the non-index epidemiological factor is
`f (t i - infection θ i) * w^(κ θ i) (infection θ i - infection θ j) *
π θ * (1 - π θ)^(κ θ i - 1)` when `α θ i = some j`.
Its sampling factor is the geometric probability of `κ θ i - 1` unsampled intermediate cases
before one sampled case, the source's `NB(1 | κ θ i - 1, π θ)`.

The full pseudo-likelihood is the product of genetic and epidemiological factors. The supplied
genetic pseudo-likelihood is reused, with factor `1` when there is no available sequence
comparison. The index case contributes only its collection-delay probability. For a measurable
likelihood with nonzero finite evidence, the joint posterior is a probability measure with
density proportional to the pseudo-likelihood relative to the joint prior; the proportionality
constant is independent of `θ`.

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson,
*Bayesian reconstruction of disease outbreaks by combining epidemiologic and genomic data*,
PLoS Computational Biology 10 (2014), e1003457, Methods, "Posterior distribution and full
likelihood", "Genetic pseudo-likelihood" and "Epidemiological pseudo-likelihood", equations
(3)–(7), https://doi.org/10.1371/journal.pcbi.1003457. -/
public theorem_wanted epidemiological_pseudoLikelihood {Θ ι σ β : Type*}
    [MeasurableSpace Θ] [Fintype ι] [Fintype σ] [DecidableEq β]
    (α : Θ → ι → Option ι) (κ : Θ → ι → ℕ+) (seq : ι → Option (σ → Option β))
    (t : ι → ℤ) (infection : Θ → ι → ℤ) (μ π : Θ → unitInterval)
    (root : Θ → ι) (f w : ℤ → ℝ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hroot : ∀ θ i, α θ i = none ↔ i = root θ)
    (htree : ∀ θ, WellFounded (fun j i => α θ i = some j))
    (hπ : ∀ θ, π θ ≠ 0)
    (hf : Summable f ∧ (∀ d, 0 ≤ f d) ∧ (∑' d : ℤ, f d) = 1 ∧
      ∀ d < 0, f d = 0)
    (hw : Summable w ∧ (∀ d, 0 ≤ w d) ∧ (∑' d : ℤ, w d) = 1 ∧
      ∀ d < 0, w d = 0) :
    let L := fun θ => fullPseudoLikelihood (α θ) (κ θ) seq t (infection θ) f w (μ θ) (π θ)
    (∀ θ i j, α θ i = some j →
      epidemiologicalFactor (α θ) (κ θ) t (infection θ) f w (π θ) i =
        f (t i - infection θ i) *
          generationDensity w ((κ θ i : ℕ) - 1) (infection θ i - infection θ j) *
          ((π θ : ℝ) * (1 - (π θ : ℝ)) ^ ((κ θ i : ℕ) - 1))) ∧
    (∀ θ i, (π θ : ℝ) * (1 - (π θ : ℝ)) ^ ((κ θ i : ℕ) - 1) =
      (geometricMeasure (π θ)).real {((κ θ i : ℕ) - 1)}) ∧
    (∀ θ, epidemiologicalFactor (α θ) (κ θ) t (infection θ) f w (π θ) (root θ) =
        f (t (root θ) - infection θ (root θ)) ∧
      caseFactor (α θ) (κ θ) seq t (infection θ) f w (μ θ) (π θ) (root θ) =
        f (t (root θ) - infection θ (root θ))) ∧
    (∀ θ, L θ = ∏ i, (geneticPseudoLikelihood (α θ) (κ θ) seq (μ θ) i).getD 1 *
      epidemiologicalFactor (α θ) (κ θ) t (infection θ) f w (π θ) i) ∧
    (Measurable L → (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior) ≠ 0 →
      (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior) ≠ ∞ →
      IsProbabilityMeasure (jointPosterior prior L) ∧
        ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
          jointPosterior prior L = prior.withDensity (fun θ => C * ENNReal.ofReal (L θ)))

end WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted
