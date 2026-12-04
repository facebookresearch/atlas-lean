/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EvolutionaryFitnessRanking
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.NormNum

/-!
# Tests for evolutionary fitness as a ranking order

The conventions of the ranking order of sets on null sets; the strong ranking order as the planned
page words it, without the clause that the set itself be better, which is not transitive; a model
of two strategies with geometric decay of the weaker one, where the density criterion applies, the
indicator of the stronger strategy is an evolutionary fitness, the weaker strategy vanishes and the
stronger one is selected; and a model showing that the density criterion needs `μstar Ov ≠ 0`.

Source: O. Kuzenkov and A. Morozov, "Towards the construction of a mathematically rigorous
framework for the modelling of evolutionary fitness", Bulletin of Mathematical Biology 81 (2019),
4675–4700, Definitions 2–5 and Theorem 1.
-/

namespace DomainsTest.Biology.Ecology.EvolutionaryFitnessRanking

open Domains.Biology.Ecology.EvolutionaryFitnessRanking MeasureTheory Filter Topology Set
open scoped ENNReal

/-! ### Null sets -/

/-- A constant presence: a unit point mass at `true` at every step. -/
private noncomputable def unitPresence : ℕ → Measure Bool := fun _ ↦ Measure.dirac true

private lemma unitPresence_univ (n : ℕ) : unitPresence n univ = 1 := by
  simp [unitPresence]

/-- The universe is better than the empty set. -/
example : Better unitPresence univ ∅ :=
  better_of_eventually_eq_zero (Eventually.of_forall fun _ ↦ measure_empty)

/-- The empty set is not better than the universe: the quotient is `1 / 0 = ∞` at every step. -/
example : ¬Better unitPresence ∅ univ := by
  intro h
  obtain ⟨n, hn⟩ := (better_iff_eventually_le.1 h 1 one_pos).exists
  rw [unitPresence_univ, measure_empty, mul_zero] at hn
  exact absurd hn (by norm_num)

/-- The empty set is better than itself, so irreflexivity needs presences not eventually zero. -/
example : Better unitPresence ∅ ∅ :=
  better_of_eventually_eq_zero (Eventually.of_forall fun _ ↦ measure_empty)

/-- The universe, whose presence is `1` at every step, is not better than itself. -/
example : ¬Better unitPresence univ univ := by
  intro h
  obtain ⟨n, hn⟩ := (better_iff_eventually_le.1 h 2⁻¹ (by norm_num)).exists
  rw [unitPresence_univ] at hn
  norm_num at hn

/-- The strong ranking order as the planned page words it, without the clause that `A` itself be
better than `B`. -/
private def PageStronglyBetter (μ : ℕ → Measure Bool) (A B : Set Bool) : Prop :=
  ∀ A' ⊆ A, MeasurableSet A' → (∃ t, μ t A' ≠ 0) → Better μ A' B

/-- That variant is not transitive: the universe is related to the empty set and the empty set,
which has no subset of nonzero presence, to the universe, but the universe is not related to
itself. -/
example : PageStronglyBetter unitPresence univ ∅ ∧ PageStronglyBetter unitPresence ∅ univ ∧
    ¬PageStronglyBetter unitPresence univ univ := by
  refine ⟨fun _ _ _ _ ↦ better_of_eventually_eq_zero (Eventually.of_forall fun _ ↦
    measure_empty), fun A' hA' _ ⟨t, ht⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (ht (by rw [subset_empty_iff.1 hA', measure_empty])).elim
  · obtain ⟨n, hn⟩ := (better_iff_eventually_le.1
      (h univ subset_rfl MeasurableSet.univ ⟨0, by rw [unitPresence_univ]; exact one_ne_zero⟩)
      2⁻¹ (by norm_num)).exists
    rw [unitPresence_univ] at hn
    norm_num at hn

/-! ### Two strategies -/

/-- Densities against the counting measure on `Bool`: `true` keeps density `1`, and `false` has
density `2⁻¹ ^ n` at step `n`. -/
private noncomputable def decayDensity (n : ℕ) (b : Bool) : ℝ≥0∞ := if b then 1 else 2⁻¹ ^ n

/-- The presences of the two-strategy model. -/
private noncomputable def decayPresence (n : ℕ) : Measure Bool :=
  Measure.count.withDensity (decayDensity n)

private lemma decayPresence_singleton (n : ℕ) (b : Bool) :
    decayPresence n {b} = decayDensity n b := by
  rw [decayPresence, withDensity_apply _ (measurableSet_singleton b), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma decayPresence_univ_le (n : ℕ) : decayPresence n univ ≤ ((2 : NNReal) : ℝ≥0∞) := by
  have huniv : (univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  calc decayPresence n univ ≤ decayPresence n {true} + decayPresence n {false} := by
        rw [huniv]; exact measure_union_le _ _
    _ = 1 + 2⁻¹ ^ n := by simp [decayPresence_singleton, decayDensity]
    _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (zero_le) (by norm_num)
    _ = ((2 : NNReal) : ℝ≥0∞) := by norm_num

/-- The density criterion applies: `η n false / η n true = 2⁻¹ ^ n → 0`, so `true` is better than
`false`. -/
private theorem decay_true_better_false : StrategyBetter decayPresence true false := by
  refine strategyBetter_of_density_ratio (μstar := Measure.count) (η := decayDensity)
    (fun _ ↦ rfl) (Ov := {true}) (Ow := {false}) (mem_nhds_discrete.2 rfl)
    (measurableSet_singleton true) (mem_nhds_discrete.2 rfl) (by simp)
    ⟨{false}, mem_nhds_discrete.2 rfl, by simp⟩ fun ε hε ↦ ?_
  filter_upwards [(ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num)).eventually (gt_mem_nhds hε)] with n hn
  rintro v' rfl w' rfl
  simpa [decayDensity] using hn

/-- The indicator of the strategy `true`. -/
private noncomputable def indicatorTrue (b : Bool) : ℝ := if b then 1 else 0

/-- The indicator of `true` is an evolutionary fitness of the two-strategy model. -/
private theorem decay_isEvolutionaryFitness :
    IsEvolutionaryFitness decayPresence indicatorTrue := by
  intro v w h
  cases v <;> cases w <;> norm_num [indicatorTrue] at h
  exact decay_true_better_false

/-- The strategy `false`, which is no global maximiser of the fitness, vanishes. -/
example : Tendsto (fun n ↦ decayPresence n {false}) atTop (𝓝 0) :=
  decay_isEvolutionaryFitness.tendsto_measure_zero decayPresence_univ_le fun x hx ↦ by
    rw [closure_discrete, mem_singleton_iff] at hx
    subst hx
    intro hmax
    have := hmax (mem_univ true)
    norm_num [indicatorTrue] at this

/-- The strategy `true` is selected: the presence of `false` tends to `0`, and the total presence
stays at least `1`. -/
example : IsSelected decayPresence {true} := by
  have hfalse : Tendsto (fun n ↦ decayPresence n {false}) atTop (𝓝 0) := by
    simp only [decayPresence_singleton, decayDensity, Bool.false_eq_true, ↓reduceIte]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hcompl : ({false}ᶜ : Set Bool) = {true} := by ext b; cases b <;> simp
  rw [← hcompl]
  refine isSelected_compl hfalse fun h ↦ ?_
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  have h1 : decayPresence n {true} ≤ decayPresence n univ := measure_mono (subset_univ _)
  rw [decayPresence_singleton] at h1
  exact absurd hn (not_lt.2 (by simpa [decayDensity] using h1))

/-! ### The density criterion needs `μstar Ov ≠ 0` -/

/-- Densities against the point mass at `false`: `2 ^ n` at `true`, which the point mass does not
see, and `1` at `false`. -/
private noncomputable def nullDensity (n : ℕ) (b : Bool) : ℝ≥0∞ := if b then 2 ^ n else 1

/-- The presences of that model: a unit point mass at `false` at every step. -/
private noncomputable def nullPresence (n : ℕ) : Measure Bool :=
  (Measure.dirac false).withDensity (nullDensity n)

private lemma nullPresence_of_mem (n : ℕ) {s : Set Bool} (hs : false ∈ s) :
    nullPresence n s = 1 := by
  classical
  rw [nullPresence, withDensity_apply _ (MeasurableSet.of_discrete), setLIntegral_dirac]
  simp [nullDensity, hs]

private lemma nullPresence_le_one (n : ℕ) (s : Set Bool) : nullPresence n s ≤ 1 :=
  (measure_mono (subset_univ s)).trans (nullPresence_of_mem n (mem_univ false)).le

/-- The neighbourhood `{true}` of `true` is null for the point mass at `false`. -/
example : Measure.dirac false ({true} : Set Bool) = 0 := by simp

/-- The ratio `nullDensity n false / nullDensity n true = 2⁻¹ ^ n` tends to `0` uniformly on the
neighbourhoods `{true}` and `{false}`. -/
example : ∀ ε > 0, ∀ᶠ n in atTop, ∀ v' ∈ ({true} : Set Bool), ∀ w' ∈ ({false} : Set Bool),
    nullDensity n w' / nullDensity n v' < ε := by
  intro ε hε
  filter_upwards [(ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2⁻¹ : ℝ≥0∞) < 1 by norm_num)).eventually (gt_mem_nhds hε)] with n hn
  rintro v' rfl w' rfl
  simpa [nullDensity, ENNReal.inv_pow] using hn

/-- In that model `true` is not better than `false`: every neighbourhood of `false` has presence
`1`, and every set has presence at most `1`. -/
example : ¬StrategyBetter nullPresence true false := by
  rintro ⟨Ov, -, Ow, hOw, -, -, h⟩
  obtain ⟨n, hn⟩ := (better_iff_eventually_le.1 h.better 2⁻¹ (by norm_num)).exists
  rw [nullPresence_of_mem n (mem_of_mem_nhds hOw)] at hn
  have := hn.trans (mul_le_mul_right (nullPresence_le_one n Ov) _)
  norm_num at this

end DomainsTest.Biology.Ecology.EvolutionaryFitnessRanking
