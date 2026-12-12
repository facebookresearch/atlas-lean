/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.StationaryIncrements
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Stationary invasion rates on the faces of a stochastic community

The sign test distinguishes the two quantifiers in Definition 2.1: every outsider must have
negative growth, but the resident with positive growth may depend on the boundary mixture.
The tests below concern stationary measures, not convergence along individual trajectories.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Biology.PopulationDynamics

/-- On a finite list of species and an auxiliary state space `Y`, the relative interior of the
face indexed by `I` consists of the density vectors and auxiliary states at which precisely the
species in `I` have positive density. For `I = ∅` all densities vanish.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §2.2, before Definition 2.1. -/
def communityInterior {n : ℕ} (Y : Type*) (I : Finset (Fin n)) :
    Set ((Fin n → ℝ≥0) × Y) := {z | ∀ i, 0 < z.1 i ↔ i ∈ I}

/-- The relative extinction boundary of a face `I` consists of states with all outsider densities
zero and at least one resident density zero. The boundary of the empty face is empty.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §2.2, before Definition 2.1. -/
def communityBoundary {n : ℕ} (Y : Type*) (I : Finset (Fin n)) :
    Set ((Fin n → ℝ≥0) × Y) := {z | (∀ i ∉ I, z.1 i = 0) ∧ ∃ i ∈ I, z.1 i = 0}

/-- For a one-step Markov kernel `κ`, the ergodic boundary laws carried by `A` are the extreme
invariant probability measures giving mass one both to the extinction set (some density zero)
and to `A`. Concentration here means full mass, not containment of the topological support.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), §§2.1–2.2, definitions of
`M`, `M^{I,+}` and `M^{I,∂}`. -/
def ergodicBoundaryLawsOn {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (A : Set ((Fin n → ℝ≥0) × Y)) : Set (Measure ((Fin n → ℝ≥0) × Y)) :=
  {μ | μ ∈ ({ν | IsProbabilityMeasure ν ∧ κ.Invariant ν} : Set (Measure _)).extremePoints ℝ≥0 ∧
    μ {z | ∃ i, z.1 i = 0} = 1 ∧ μ A = 1}

/-- For species-specific mean growth observables `g` on the community state, the invasion rate at
law `μ` is `∫ gᵢ dμ`. For discrete time `gᵢ` is the environmental mean log fitness; for a diffusion
it is the drift minus half the diagonal environmental variance times the squared noise coefficient.
This real integral takes Mathlib's default value zero outside its integrability domain.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), (2.3) and §3.1. -/
noncomputable def invasionRate {ι Z : Type*} [MeasurableSpace Z] (g : ι → Z → ℝ)
    (μ : Measure Z) (i : ι) : ℝ := ∫ z, g i z ∂μ

/-- For a finite community with transition `κ` and integrable mean growth observables `g` at the
laws being tested, the finite-convex-hull test for `I` requires an ergodic extinction-set law on
its relative interior, negative growth of every outsider at every finite convex mixture of such
laws, and, unless `I` is empty, a positive growth rate of some member of `I` at each finite convex
mixture of ergodic laws on its relative boundary. The positive species may depend on the mixture.
This is a sign test on measures, not a pathwise extinction assertion. The definition itself
uses totalized real integrals and takes no integrability premise.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), Definition 2.1, (2.8)–(2.9),
with `Conv` here denoting the algebraic convex hull. -/
def passesFiniteMixtureTest {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (g : Fin n → ((Fin n → ℝ≥0) × Y) → ℝ) (I : Finset (Fin n)) : Prop :=
  let A := ergodicBoundaryLawsOn κ (communityInterior Y I)
  let B := ergodicBoundaryLawsOn κ (communityBoundary Y I)
  A.Nonempty ∧ (∀ μ ∈ convexHull ℝ≥0 A, ∀ i ∉ I, invasionRate g μ i < 0) ∧
    (I.Nonempty → ∀ ν ∈ convexHull ℝ≥0 B, ∃ i ∈ I, 0 < invasionRate g ν i)

/-- For an integrable mean growth observable of each outsider at every ergodic boundary law on
`I`'s relative interior, the finite-mixture test is equivalent to testing outsider negativity just
on those ergodic laws. Nonemptiness and the resident test on *every* relative-boundary mixture
are unchanged; integrability of resident growth is not needed for this equivalence of sign tests.

Sources: derived here from the finite-mixture form of Hening, Nguyen and Chesson,
J. Math. Biol. 82 (2021), Definition 2.1. -/
theorem passesFiniteMixtureTest_iff {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel ((Fin n → ℝ≥0) × Y) ((Fin n → ℝ≥0) × Y))
    (g : Fin n → ((Fin n → ℝ≥0) × Y) → ℝ) (I : Finset (Fin n))
    (hint : ∀ μ ∈ ergodicBoundaryLawsOn κ (communityInterior Y I), ∀ i ∉ I, Integrable (g i) μ) :
    passesFiniteMixtureTest κ g I ↔
      (ergodicBoundaryLawsOn κ (communityInterior Y I)).Nonempty ∧
      (∀ μ ∈ ergodicBoundaryLawsOn κ (communityInterior Y I), ∀ i ∉ I, invasionRate g μ i < 0) ∧
      (I.Nonempty → ∀ ν ∈ convexHull ℝ≥0 (ergodicBoundaryLawsOn κ (communityBoundary Y I)),
        ∃ i ∈ I, 0 < invasionRate g ν i) := by
  constructor
  · rintro ⟨ha, hn, hp⟩
    exact ⟨ha, fun μ hm => hn μ (subset_convexHull _ _ hm), hp⟩
  · rintro ⟨ha, hn, hp⟩
    refine ⟨ha, fun μ hm i hi => ?_, hp⟩
    exact (integrable_integral_neg_of_mem_convexHull
      (fun ν hν => ⟨hint ν hν i hi, hn ν hν i hi⟩) hm).2

/-- Consider a one-step update `T` drawing an independent environment with probability law `Q`
from a state with stationary probability law `μ`: the measurable update sends `μ × Q` to `μ`.
If a measurable real density `x` is positive `μ`-almost everywhere, its update is `x` times a
strictly positive fitness `F` almost everywhere, and `log F` is jointly integrable, then its
discrete invasion rate (the state average of mean log fitness) vanishes. No moment assumption on
`log x` or ergodicity assumption is required for this identity.

Sources: Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021), Proposition 2.1; the identity
under joint integrability for a general stationary update is derived here. -/
theorem meanLogFitness_eq_zero_of_stationary {Z Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ]
    {μ : Measure Z} [IsProbabilityMeasure μ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {T : Z × Ξ → Z} (hT : MeasurePreserving T (μ.prod Q) μ)
    {x : Z → ℝ} (hx : Measurable x) (hr : ∀ᵐ z ∂μ, 0 < x z)
    {F : Z × Ξ → ℝ} (hf : ∀ᵐ p ∂μ.prod Q, 0 < F p)
    (hstep : ∀ᵐ p ∂μ.prod Q, x (T p) = x p.1 * F p)
    (hint : Integrable (fun p => Real.log (F p)) (μ.prod Q)) :
    (∫ z, ∫ ξ, Real.log (F (z, ξ)) ∂Q ∂μ) = 0 := by
  have hfst : MeasurePreserving Prod.fst (μ.prod Q) μ := measurePreserving_fst
  have h := (hT.hasLaw.identDistrib hfst.hasLaw).comp (Real.measurable_log.comp hx)
  have heq : (fun p => Real.log (x (T p)) - Real.log (x p.1)) =ᵐ[μ.prod Q]
      fun p => Real.log (F p) := by
    filter_upwards [hfst.quasiMeasurePreserving.tendsto_ae hr, hf, hstep] with p hp hF hs
    rw [hs, Real.log_mul hp.ne' hF.ne', add_sub_cancel_left]
  rw [← integral_prod _ hint, ← integral_congr_ae heq]
  exact h.integral_sub_eq_zero (hint.congr heq.symm)

/-- The invasion rate of a finite nonnegative mixture is the corresponding weighted sum of the
component invasion rates, provided the chosen species' growth is integrable at each component.
In particular this applies to simplex weights (sum one); normalization is not needed for linearity.

Sources: derived here from (2.3) in Hening, Nguyen and Chesson, J. Math. Biol. 82 (2021). -/
theorem invasionRate_weightedSum {ι Z J : Type*} [MeasurableSpace Z] [Fintype J]
    (g : ι → Z → ℝ) (μ : J → Measure Z) (w : J → ℝ≥0) (i : ι)
    (hint : ∀ j, Integrable (g i) (μ j)) :
    invasionRate g (∑ j, w j • μ j) i = ∑ j, (w j : ℝ) * invasionRate g (μ j) i := by
  unfold invasionRate
  rw [integral_finsetSum_measure (fun j _ => (hint j).smul_measure_nnreal (c := w j))]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

end Biology.PopulationDynamics
