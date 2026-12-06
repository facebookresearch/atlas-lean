/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace WantedExt.Biology.EvolutionaryFitnessWanted

open Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

/-- For measures `μ_t` on `V` indexed by time `t`, a set `A` is better than a set `B` when `A` and
`B` are measurable, `μ_t(A) > 0` for all sufficiently large `t`, and `μ_t(B) / μ_t(A) → 0` as
`t → ∞` (masses in `[0, ∞]`, with `∞ / ∞` read as `0`). Kuzenkov and Morozov (2019, Definitions 2–4)
set this up for Borel measures on a compact metric space of strategies with `μ_t(V) ≤ c`. -/
def BetterSet {V : Type*} [MeasurableSpace V] (μ : ℝ → Measure V) (A B : Set V) : Prop :=
  MeasurableSet A ∧ MeasurableSet B ∧
    (∀ᶠ t in atTop, 0 < μ t A) ∧
    Tendsto (fun t => μ t B / μ t A) atTop (𝓝 0)

/-- `A` is strongly better than `B` when `A` is better than `B` and every measurable `C ⊆ A` with
`μ_t(C) > 0` for some `t ≥ 0` is better than `B`. The source's "μ-nonzero subset" carries no time;
here it means positive mass at some `t ≥ 0`. Kuzenkov and Morozov (2019, Definitions 2–4) set this
up for Borel measures on a compact metric space of strategies with `μ_t(V) ≤ c`. -/
def StronglyBetterSet {V : Type*} [MeasurableSpace V]
    (μ : ℝ → Measure V) (A B : Set V) : Prop :=
  BetterSet μ A B ∧
    ∀ C : Set V, C ⊆ A → MeasurableSet C →
      (∃ t : ℝ, 0 ≤ t ∧ 0 < μ t C) → BetterSet μ C B

/-- A strategy `v` is better than a strategy `w` when, for every `t ≥ 0`, every neighbourhood of `v`
and every neighbourhood of `w` has positive `μ_t`-mass, and some neighbourhood of `v` is strongly
better than some neighbourhood of `w`. Here "μ-nonzero" means positive mass at every `t ≥ 0`.
Kuzenkov and Morozov (2019, Definitions 2–4) set this up for Borel measures on a compact metric
space of strategies with `μ_t(V) ≤ c`. -/
def BetterStrategy {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    (μ : ℝ → Measure V) (v w : V) : Prop :=
  (∀ t : ℝ, 0 ≤ t → v ∈ (μ t).support ∧ w ∈ (μ t).support) ∧
    ∃ A B : Set V, A ∈ 𝓝 v ∧ B ∈ 𝓝 w ∧ StronglyBetterSet μ A B

/-- **Density criterion for the ranking of evolutionary strategies.**
Let strategies form a compact metric space with its Borel sigma-algebra. Their populations
are finite measures whose masses on measurable sets depend smoothly on nonnegative time
and whose total masses have a common finite bound. Suppose these measures have measurable,
nonnegative, finite-valued densities with respect to a fixed reference measure, every
neighbourhood of both strategies has positive population mass at every nonnegative time,
and the reference measure is finite on some neighbourhood of the inferior strategy, a
hypothesis added to the source's Theorem 1, which is stated for some fixed measure.
If the inferior-to-superior density ratio tends uniformly to zero on a product of measurable
neighbourhoods, the first strategy is better than the second.

Density and mass ratios use nonnegative extended-real division: a positive numerator over
zero is infinite, and zero over zero is zero. On positive finite denominators this agrees
with the ordinary ratio. Uniform convergence uses one eventual time bound for each positive
epsilon, simultaneously for all pairs in the two neighbourhoods. Zero denominators require
zero numerators in this condition; strict positivity of all densities is unnecessary.
Strong preference quantifies subsets having positive population mass at any nonnegative
time, so it includes positive subsets at each fixed observation time.

Source: O. Kuzenkov and A. Morozov, "Towards the construction of a mathematically rigorous
framework for the modelling of evolutionary fitness", Bulletin of Mathematical Biology 81
(2019), 4675–4700, Definitions 2–4, Theorem 1 (p. 4683), and Appendix A (pp. 4695–4696),
https://doi.org/10.1007/s11538-019-00602-3. -/
public theorem_wanted betterStrategy_of_uniform_densityRatio
    {V : Type*} [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : ℝ → Measure V) (μref : Measure V) (η : V → ℝ → ℝ≥0)
    (hfinite : ∀ t : ℝ, 0 ≤ t → IsFiniteMeasure (μ t))
    (hsmooth : ∀ A : Set V, MeasurableSet A →
      ContDiffOn ℝ ∞ (fun t => (μ t).real A) (Set.Ici 0))
    (hbounded : ∃ c : ℝ≥0, ∀ t : ℝ, 0 ≤ t → μ t Set.univ ≤ (c : ℝ≥0∞))
    (hη : ∀ t : ℝ, 0 ≤ t → Measurable (fun x => η x t))
    (hdensity : ∀ t : ℝ, 0 ≤ t →
      μ t = μref.withDensity (fun x => (η x t : ℝ≥0∞)))
    (v w : V)
    (hv : ∀ t : ℝ, 0 ≤ t → v ∈ (μ t).support)
    (hw : ∀ t : ℝ, 0 ≤ t → w ∈ (μ t).support)
    (hlocal : ∃ N : Set V, N ∈ 𝓝 w ∧ μref N < (⊤ : ℝ≥0∞))
    (A B : Set V) (hA : A ∈ 𝓝 v) (hB : B ∈ 𝓝 w)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hratio : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in atTop,
      ∀ v' ∈ A, ∀ w' ∈ B, (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < ε) :
    BetterStrategy μ v w

end WantedExt.Biology.EvolutionaryFitnessWanted
