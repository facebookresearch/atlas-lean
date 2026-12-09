/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
import Domains.Biology.Ecology.EvolutionaryFitnessRanking

/-!
# Density criterion for the ranking of evolutionary strategies

On a compact metric space of strategies with its Borel sigma-algebra, for populations `μ t`
that are finite measures for `t ≥ 0`, with masses smooth on `[0, ∞)` and a uniform total-mass
bound, with measurable finite-valued densities `η` against a fixed reference measure `μref`,
finite on some neighbourhood of the inferior strategy, and with both strategies in the support
of every `μ t` for `t ≥ 0`, uniform convergence of the inferior-to-superior density ratio to zero
on a product of measurable neighbourhoods implies the first strategy is better than the second.
The finiteness, smoothness and boundedness hypotheses are not needed for the proof. The
mass-ratio limit comes from
`Domains.Biology.Ecology.EvolutionaryFitnessRanking.strategyBetter_of_density_ratio` applied to the
densities extended to all times; eventual positivity of the mass of subsets comes from the support
hypotheses and the ratio condition, which forces zero densities on the inferior neighbourhood
whenever some density vanishes on the superior side.

## Main definitions

* `BetterSet`, `StronglyBetterSet`, `BetterStrategy`: better and strongly better sets of
  strategies, following Kuzenkov and Morozov (2019, Definitions 2–4).

## Main results

* `betterStrategy_of_uniform_densityRatio`: the density criterion on a compact metric space of
  strategies with its Borel sigma-algebra, assuming finite measures with smoothly varying
  masses and a uniform total-mass bound, measurable finite-valued densities, support at both
  strategies, finiteness of the reference measure on some neighbourhood of the inferior
  strategy, and uniform density-ratio convergence on measurable neighbourhoods.

Source: O. Kuzenkov and A. Morozov, "Towards the construction of a mathematically rigorous
framework for the modelling of evolutionary fitness", Bulletin of Mathematical Biology 81
(2019), 4675–4700, Definitions 2–4, Theorem 1 (p. 4683), and Appendix A (pp. 4695–4696),
https://doi.org/10.1007/s11538-019-00602-3.
-/

@[expose] public section

namespace WantedExt.Biology.EvolutionaryFitnessWanted

open Filter MeasureTheory Domains.Biology.Ecology.EvolutionaryFitnessRanking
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

-- A set with positive mass at some nonnegative time has positive reference mass.
private lemma ref_ne_zero {V : Type*} [MeasurableSpace V]
    (μ : ℝ → Measure V) (μref : Measure V) (η : V → ℝ → ℝ≥0)
    (hdensity : ∀ t : ℝ, 0 ≤ t →
      μ t = μref.withDensity (fun x => (η x t : ℝ≥0∞)))
    (C : Set V) (hC : ∃ t : ℝ, 0 ≤ t ∧ 0 < μ t C) :
    μref C ≠ 0 := by
  obtain ⟨t0, ht0, hpos⟩ := hC
  exact fun h0 => hpos.ne' (by
    rw [hdensity t0 ht0]
    exact withDensity_absolutelyContinuous μref _ h0)

-- Neighbourhoods of a support point have positive mass.
private lemma pos_of_mem_nhds {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    (μ : ℝ → Measure V) (x : V) (S : Set V)
    (hx : ∀ t : ℝ, 0 ≤ t → x ∈ (μ t).support)
    (hS : S ∈ 𝓝 x) (t : ℝ) (ht : 0 ≤ t) :
    0 < μ t S :=
  (Measure.mem_support_iff_forall x).1 (hx t ht) S hS

-- Subsets of `A` with positive mass at some nonnegative time have eventually positive mass:
-- at large times a vanishing mass would force a vanishing density somewhere in `C`, hence
-- everywhere in `B` by the ratio bound, against the support hypothesis at `w`.
private lemma eventually_pos {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    (μ : ℝ → Measure V) (μref : Measure V) (η : V → ℝ → ℝ≥0)
    (hη : ∀ t : ℝ, 0 ≤ t → Measurable (fun x => η x t))
    (hdensity : ∀ t : ℝ, 0 ≤ t →
      μ t = μref.withDensity (fun x => (η x t : ℝ≥0∞)))
    (w : V) (hw : ∀ t : ℝ, 0 ≤ t → w ∈ (μ t).support)
    (A B : Set V) (hB : B ∈ 𝓝 w)
    (hratio : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in atTop,
      ∀ v' ∈ A, ∀ w' ∈ B, (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < ε)
    (C : Set V) (hCA : C ⊆ A) (hC : ∃ t : ℝ, 0 ≤ t ∧ 0 < μ t C) :
    ∀ᶠ t in atTop, 0 < μ t C := by
  have hCref : μref C ≠ 0 := ref_ne_zero μ μref η hdensity C hC
  have h1 : ∀ᶠ (t : ℝ) in atTop, ∀ v' ∈ A, ∀ w' ∈ B,
      (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < (1 : ℝ≥0) := hratio 1 one_pos
  have hnonneg : ∀ᶠ (t : ℝ) in atTop, 0 ≤ t := eventually_ge_atTop (0 : ℝ)
  filter_upwards [h1, hnonneg] with t ht htnn
  by_contra hcon
  have htC0 : μ t C = 0 := le_antisymm (le_of_not_gt hcon) zero_le
  have hmeas : Measurable (fun x => (η x t : ℝ≥0∞)) := (hη t htnn).coe_nnreal_ennreal
  have hwdC0 : μref ({x | (η x t : ℝ≥0∞) ≠ 0} ∩ C) = 0 := by
    have hwd : μref.withDensity (fun x => (η x t : ℝ≥0∞)) C = 0 := by
      rw [← hdensity t htnn]
      exact htC0
    exact (withDensity_apply_eq_zero hmeas).1 hwd
  obtain ⟨v0, hv0C, hv00⟩ : ∃ v0 ∈ C, (η v0 t : ℝ≥0∞) = 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : C ⊆ {x | (η x t : ℝ≥0∞) ≠ 0} := fun x hx => hnone x hx
    have hinter : {x | (η x t : ℝ≥0∞) ≠ 0} ∩ C = C :=
      Set.inter_eq_self_of_subset_right hsub
    rw [hinter] at hwdC0
    exact hCref hwdC0
  have hB0 : ∀ w' ∈ B, (η w' t : ℝ≥0∞) = 0 := by
    intro w' hw'
    have hlt : (η w' t : ℝ≥0∞) / (η v0 t : ℝ≥0∞) < (1 : ℝ≥0) :=
      ht v0 (hCA hv0C) w' hw'
    rw [hv00] at hlt
    by_contra hne
    rw [ENNReal.div_zero hne] at hlt
    exact not_top_lt hlt
  have hwdB0 : μref.withDensity (fun x => (η x t : ℝ≥0∞)) B = 0 := by
    rw [withDensity_apply_eq_zero hmeas]
    have hempty : {x | (η x t : ℝ≥0∞) ≠ 0} ∩ B = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hne, hxB⟩
      exact hne (hB0 x hxB)
    rw [hempty, measure_empty]
  have htB0 : μ t B = 0 := by
    rw [hdensity t htnn]
    exact hwdB0
  have htBpos : 0 < μ t B := pos_of_mem_nhds μ w B hw hB t htnn
  rw [htB0] at htBpos
  exact lt_irrefl _ htBpos

-- The uniform ratio bound for extended-real epsilons.
private lemma hratio_ennreal {V : Type*} (η : V → ℝ → ℝ≥0)
    (A B : Set V)
    (hratio : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ t in atTop,
      ∀ v' ∈ A, ∀ w' ∈ B, (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < ε)
    (ε0 : ℝ≥0∞) (hε0 : 0 < ε0) :
    ∀ᶠ t in atTop, ∀ v' ∈ A, ∀ w' ∈ B,
      (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < ε0 := by
  rcases eq_or_ne ε0 ⊤ with rfl | hne
  · filter_upwards [hratio 1 one_pos] with t ht v' hv' w' hw'
    calc (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < (1 : ℝ≥0) := ht v' hv' w' hw'
      _ < ⊤ := ENNReal.coe_lt_top
  · have hpos : 0 < ε0.toNNReal := ENNReal.toNNReal_pos (ne_of_gt hε0) hne
    have hcoe : ((ε0.toNNReal : ℝ≥0) : ℝ≥0∞) = ε0 := ENNReal.coe_toNNReal hne
    filter_upwards [hratio ε0.toNNReal hpos] with t ht v' hv' w' hw'
    simpa [hcoe] using ht v' hv' w' hw'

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
public theorem betterStrategy_of_uniform_densityRatio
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
    BetterStrategy μ v w := by
  -- The source's standing finiteness, smoothness and boundedness hypotheses are not needed.
  have _ := hfinite
  have _ := hsmooth
  have _ := hbounded
  set μ' : ℝ → Measure V := fun t => μref.withDensity (fun x => (η x t : ℝ≥0∞)) with hμ'_def
  have hagree : ∀ t : ℝ, 0 ≤ t → μ' t = μ t := by
    intro t ht
    simp only [hμ'_def]
    exact (hdensity t ht).symm
  have hApos0 : 0 < μ 0 A := pos_of_mem_nhds μ v A hv hA 0 le_rfl
  have hAref : μref A ≠ 0 := ref_ne_zero μ μref η hdensity A ⟨0, le_rfl, hApos0⟩
  have hfin : μref.FiniteAtFilter (𝓝 w) := hlocal
  have hratio' : ∀ ε > 0, ∀ᶠ t in atTop, ∀ v' ∈ A, ∀ w' ∈ B,
      (η w' t : ℝ≥0∞) / (η v' t : ℝ≥0∞) < ε := fun ε hε => hratio_ennreal η A B hratio ε hε
  have hstrat : StrategyBetter μ' v w :=
    strategyBetter_of_density_ratio (μstar := μref) (η := fun t x => (η x t : ℝ≥0∞))
      (fun t => by simp only [hμ'_def]) (Ov := A) (Ow := B) hA hAm hB hAref hfin hratio'
  obtain ⟨Ov, hOv, Ow, hOw, hOvm, hOwm, hSB⟩ := hstrat
  have hA'n : Ov ∩ A ∈ 𝓝 v := inter_mem hOv hA
  have hB'n : Ow ∩ B ∈ 𝓝 w := inter_mem hOw hB
  have hA'm : MeasurableSet (Ov ∩ A) := hOvm.inter hAm
  have hB'm : MeasurableSet (Ow ∩ B) := hOwm.inter hBm
  have hA'pos0 : 0 < μ 0 (Ov ∩ A) := pos_of_mem_nhds μ v (Ov ∩ A) hv hA'n 0 le_rfl
  have key : ∀ C ⊆ Ov ∩ A, MeasurableSet C → (∃ t : ℝ, 0 ≤ t ∧ 0 < μ t C) →
      BetterSet μ C (Ow ∩ B) := by
    intro C hCA' hCm hCpos
    have hCA : C ⊆ A := hCA'.trans Set.inter_subset_right
    have hCOv : C ⊆ Ov := hCA'.trans Set.inter_subset_left
    have hpos : ∀ᶠ t in atTop, 0 < μ t C :=
      eventually_pos μ μref η hη hdensity w hw A B hB hratio C hCA hCpos
    obtain ⟨t0, ht0, hpos0⟩ := hCpos
    have hCne : ∃ t, μ' t C ≠ 0 := ⟨t0, by rw [hagree t0 ht0]; exact ne_of_gt hpos0⟩
    have hBetter : Better μ' C (Ow ∩ B) :=
      (hSB.2 C hCOv hCm hCne).mono subset_rfl Set.inter_subset_left
    refine ⟨hCm, hB'm, hpos, ?_⟩
    have heq : (fun t => μ' t (Ow ∩ B) / μ' t C) =ᶠ[atTop] (fun t => μ t (Ow ∩ B) / μ t C) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hagree t ht]
    exact Tendsto.congr' heq hBetter
  have hSBSet : StronglyBetterSet μ (Ov ∩ A) (Ow ∩ B) :=
    ⟨key (Ov ∩ A) subset_rfl hA'm ⟨0, le_rfl, hA'pos0⟩, key⟩
  exact ⟨fun t ht => ⟨hv t ht, hw t ht⟩, Ov ∩ A, Ow ∩ B, hA'n, hB'n, hSBSet⟩

end WantedExt.Biology.EvolutionaryFitnessWanted
