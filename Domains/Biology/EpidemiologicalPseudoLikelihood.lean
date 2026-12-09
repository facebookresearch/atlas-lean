/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.GeneticPseudoLikelihood
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Factorization of the epidemiological pseudo-likelihood and its posterior

In a finite sampled outbreak, each non-index case has a closest sampled ancestor and a
positive generation count to it; every case has an integer collection date and an
augmented integer infection date. The epidemiological factor of a non-index case is the
product of its collection-delay probability, the generation-time convolution density over
its infection-date gap and the geometric sampling probability of its unsampled
intermediate cases. The full pseudo-likelihood is the product over all cases of their
genetic and epidemiological factors; for a measurable pseudo-likelihood with nonzero
finite evidence, weighting the joint prior by it and normalizing by its evidence gives
the joint posterior, a probability measure whose density is proportional to the
pseudo-likelihood with a constant independent of the parameter.

## Main results

* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.generationDensity`: the
  `(n + 1)`-fold discrete convolution of a generation-time mass function.
* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.epidemiologicalFactor`: the
  epidemiological factor of one case.
* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.caseFactor`: the combined
  genetic and epidemiological factor of one case.
* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.fullPseudoLikelihood`: the
  product of the case factors over all cases.
* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.jointPosterior`: the posterior
  obtained by weighting a joint prior by a likelihood.
* `WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted.epidemiological_pseudoLikelihood`:
  the non-index factor, its geometric sampling term, the index case, the full product
  and the posterior.

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson,
*Bayesian reconstruction of disease outbreaks by combining epidemiologic and genomic data*,
PLoS Computational Biology 10 (2014), e1003457, Methods, "Posterior distribution and full
likelihood", "Genetic pseudo-likelihood" and "Epidemiological pseudo-likelihood", equations
(3)–(7), https://doi.org/10.1371/journal.pcbi.1003457.
-/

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

/-- The epidemiological factor of case `i`: when `α i = some j` it is
`f (t i - infection i) * generationDensity w (κ i - 1) (infection i - infection j) *
(π * (1 - π) ^ (κ i - 1))`; a case without a sampled ancestor (`α i = none`) contributes
only `f (t i - infection i)`. When `f` and `w` are delay mass functions and `π` is the sampling
probability, the three factors are the collection-delay probability, the probability of the
infection-date gap over `κ i` generations and the geometric probability of `κ i - 1` unsampled
intermediate cases.

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, PLoS Comput.
Biol. 10 (2014) e1003457, Methods, "Epidemiological pseudo-likelihood", Eq. (7); the
`α i = none` branch follows the source's first-case term `p(t₁ | T₁^inf)` in Eq. (3). -/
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

/-- The full pseudo-likelihood `∏ i, caseFactor α κ seq t infection f w μ π i`: the product
over all cases of their case factors, for observed sequences `seq` and integer collection
dates `t`, at sampled ancestries `α`, positive generation counts `κ`, integer infection
dates `infection`, delay functions `f`, `w` and mutation/sampling rates `μ`, `π`.

Source: T. Jombart, A. Cori, X. Didelot, S. Cauchemez, C. Fraser and N. Ferguson, PLoS Comput.
Biol. 10 (2014) e1003457, Methods, "Posterior distribution and full likelihood", Eq. (3),
without the factors the source calls constant. -/
noncomputable def fullPseudoLikelihood {ι σ β : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq β] (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β))
    (t infection : ι → ℤ) (f w : ℤ → ℝ) (μ π : ℝ) : ℝ :=
  ∏ i, caseFactor α κ seq t infection f w μ π i

/-- The posterior obtained by weighting a joint prior by the pseudo-likelihood and dividing
by its evidence. A probability interpretation requires nonzero finite evidence. -/
noncomputable def jointPosterior {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ)
    (L : Θ → ℝ) : Measure Θ :=
  prior.withDensity fun θ => (∫⁻ η, ENNReal.ofReal (L η) ∂prior)⁻¹ * ENNReal.ofReal (L θ)

private theorem sequencedAncestor_eq_none_of_ancestor_none {ι σ β : Type*}
    (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β))
    (n : ℕ) (i : ι) (h : α i = none) :
    sequencedAncestor α κ seq n i = none := by
  cases n with
  | zero => rfl
  | succ n => simp [sequencedAncestor, h]

private theorem geneticPseudoLikelihood_eq_none_of_ancestor_none {ι σ β : Type*}
    [Fintype ι] [Fintype σ] [DecidableEq β]
    (α : ι → Option ι) (κ : ι → ℕ+) (seq : ι → Option (σ → Option β))
    (μ : ℝ) (i : ι) (h : α i = none) :
    geneticPseudoLikelihood α κ seq μ i = none := by
  have hseq := sequencedAncestor_eq_none_of_ancestor_none α κ seq (Fintype.card ι) i h
  cases hsi : seq i with
  | none => simp [geneticPseudoLikelihood, hsi]
  | some s => simp [geneticPseudoLikelihood, hsi, hseq]

private theorem isProbabilityMeasure_jointPosterior_of {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (L : Θ → ℝ) (hL : Measurable L)
    (hne : (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior) ≠ 0)
    (hfin : (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior) ≠ ∞) :
    IsProbabilityMeasure (jointPosterior prior L) ∧
      ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
        jointPosterior prior L = prior.withDensity (fun θ => C * ENNReal.ofReal (L θ)) := by
  have hmeas : Measurable fun θ => ENNReal.ofReal (L θ) := hL.ennreal_ofReal
  have hCpos : 0 < (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior)⁻¹ := ENNReal.inv_pos.mpr hfin
  have hCfin : (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)
  refine ⟨?_, (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior)⁻¹, hCpos, hCfin, rfl⟩
  unfold jointPosterior
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_const_mul _ hmeas]
  exact ENNReal.inv_mul_cancel hne hfin

/-- **Factorization of the epidemiological pseudo-likelihood and its posterior.** In a finite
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
public theorem epidemiological_pseudoLikelihood {Θ ι σ β : Type*}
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
          jointPosterior prior L = prior.withDensity (fun θ => C * ENNReal.ofReal (L θ))) := by
  -- The tree shape and the delay laws are part of the interface; the argument below is
  -- uniform in them.
  have _htree := htree
  have _hf := hf
  have _hw := hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ i j hij
    simp only [epidemiologicalFactor, hij]
  · intro θ i
    rw [geometricMeasure_real_singleton (hπ θ)]
    exact mul_comm _ _
  · intro θ
    have hr : α θ (root θ) = none := (hroot θ (root θ)).mpr rfl
    exact ⟨by simp only [epidemiologicalFactor, hr], by simp only [caseFactor, hr]⟩
  · intro θ
    simp only [fullPseudoLikelihood]
    apply Finset.prod_congr rfl
    intro i _
    cases hα : α θ i with
    | none =>
      have hgen := geneticPseudoLikelihood_eq_none_of_ancestor_none (α θ) (κ θ) seq (↑(μ θ))
        i hα
      simp [caseFactor, epidemiologicalFactor, hα, hgen]
    | some j => simp only [caseFactor, hα]
  · intro hL hne hfin
    exact isProbabilityMeasure_jointPosterior_of prior _ hL hne hfin

end WantedExt.Biology.EpidemiologicalPseudoLikelihoodWanted
