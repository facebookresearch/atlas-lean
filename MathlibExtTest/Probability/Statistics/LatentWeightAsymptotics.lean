/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LatentWeightAsymptotics
import Mathlib.Probability.HasLawExists
import Mathlib.Tactic.NormNum

/-! # Tests for the asymptotics of the plug-in exchangeable weight

The empirical distribution of a short sequence of letters, the minimizers of the point mass at
the word `01` in the orbits of the binary words of length `2` (unique in every orbit), and a
non-vacuity check: the hypotheses of the asymptotic theorem hold for an independent identically
distributed sequence with any law `P`, which Mathlib's `exists_iid` provides. -/

namespace MathlibExtTest.Probability.Statistics.LatentWeightAsymptotics

open Convexity MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LatentWeight

/-! ### Empirical distributions -/

/-- The sequence `false, true, false, false, …`. -/
abbrev seq : ℕ → Bool := fun k => k == 1

/-- Of the first two letters `false, true`, half are `true`. -/
example : (empiricalDistribution seq 2).weights true = 1 / 2 := by
  rw [weights_empiricalDistribution (by norm_num)]
  have : (Finset.filter (fun k => seq k = true) (Finset.range 2)) = {1} := by decide
  rw [this]
  norm_num

/-- Of the first three letters `false, true, false`, two thirds are `false`. -/
example : (empiricalDistribution seq 3).weights false = 2 / 3 := by
  rw [weights_empiricalDistribution (by norm_num)]
  have : (Finset.filter (fun k => seq k = false) (Finset.range 3)) = {0, 2} := by decide
  rw [this]
  norm_num

/-- With no observation, the empirical distribution is the point mass at the first letter. -/
example : (empiricalDistribution seq 0).weights false = 1 := by
  simp [empiricalDistribution]
  decide

/-! ### Minimizers in the orbits -/

/-- The word `01`. -/
abbrev w01 : Fin 2 → Bool := ![false, true]

/-- The word `10`. -/
abbrev w10 : Fin 2 → Bool := ![true, false]

/-- The point mass at `01`. -/
noncomputable abbrev δ01 : StdSimplex ℝ (Fin 2 → Bool) := StdSimplex.single w01

/-- In the orbit `{01, 10}`, the point mass at `01` is minimal only at `10`. -/
example : orbitMinimizers δ01 {w01, w10} = {w10} := by
  have : Nonempty ({w01, w10} : Finset (Fin 2 → Bool)) := ⟨⟨w10, by decide⟩⟩
  have hmin : ⨅ y : ({w01, w10} : Finset (Fin 2 → Bool)), δ01.weights y = 0 :=
    le_antisymm ((ciInf_le (Finite.bddBelow_range fun y : ({w01, w10} : Finset _) =>
      δ01.weights y) ⟨w10, by decide⟩).trans (by simp)) (le_ciInf fun y => δ01.weights_nonneg y)
  ext y
  simp only [mem_orbitMinimizers, hmin, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · simp at h
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by simp⟩

/-! ### Non-vacuity -/

/-- The law with weights `P` on a finite type with measurable singletons. -/
noncomputable def lawOf {α : Type*} [Fintype α] [MeasurableSpace α] (P : StdSimplex ℝ α) :
    Measure α :=
  ∑ x, ENNReal.ofReal (P.weights x) • Measure.dirac x

theorem lawOf_apply {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) (s : Set α) :
    lawOf P s = ∑ x, ENNReal.ofReal (P.weights x) * s.indicator 1 x := by
  simp [lawOf, Measure.dirac_apply]

theorem lawOf_singleton {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) (x : α) : (lawOf P).real {x} = P.weights x := by
  classical
  rw [measureReal_def, lawOf_apply, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp [P.weights_nonneg x]

local instance {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) : IsProbabilityMeasure (lawOf P) := by
  constructor
  rw [lawOf_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => P.weights_nonneg x, P.total_of_fintype,
    ENNReal.ofReal_one]

/-- For every distribution `P` on the binary words of length `2`, an independent identically
distributed sequence with law `P` exists, so the hypotheses of
`latentWeight_empiricalDistribution_asymptotics` can be met. -/
example (P : StdSimplex ℝ (Fin 2 → Bool)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → Fin 2 → Bool), (∀ x, μ.real {ω | X 0 ω = x} = P.weights x) ∧
        iIndepFun X μ ∧ ∀ n, IdentDistrib (X n) (X 0) μ μ := by
  obtain ⟨Ω, mΩ, μ, X, hXm, hlaw, hind, hprob⟩ := exists_iid ℕ (lawOf P)
  refine ⟨Ω, mΩ, μ, hprob, X, fun x => ?_, hind, fun n =>
    ⟨(hXm n).aemeasurable, (hXm 0).aemeasurable, (hlaw n).map_eq.trans (hlaw 0).map_eq.symm⟩⟩
  rw [← lawOf_singleton P x, ← (hlaw 0).map_eq,
    map_measureReal_apply (hXm 0) (measurableSet_singleton x)]
  rfl

end MathlibExtTest.Probability.Statistics.LatentWeightAsymptotics
