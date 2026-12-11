/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SpreadLemma
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Tests for spread probability mass functions and the spread lemma. -/

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace SpreadLemmaTests

private def singletonFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard 1

private theorem card_singletonFamily (n : ℕ) : (singletonFamily n).card = n := by
  simp [singletonFamily, card_powersetCard]

private noncomputable def singletonPMF (n : ℕ) (hn : n ≠ 0) : PMF (Finset (Fin n)) := by
  classical
  refine PMF.ofFinset
    (fun A ↦ if A ∈ singletonFamily n then ENNReal.ofReal (1 / (n : ℝ)) else 0)
    (singletonFamily n) ?_ (fun A hA ↦ by simp [hA])
  calc
    _ = ∑ _A ∈ singletonFamily n, ENNReal.ofReal (1 / (n : ℝ)) :=
      sum_congr rfl fun A hA ↦ ite_eq_left hA
    _ = ENNReal.ofReal (∑ _A ∈ singletonFamily n, 1 / (n : ℝ)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)).symm
    _ = 1 := by
      simp [card_singletonFamily, hn]

private theorem singletonPMF_apply_real (n : ℕ) (hn : n ≠ 0) (A : Finset (Fin n)) :
    ((singletonPMF n hn) A).toReal = if A ∈ singletonFamily n then 1 / (n : ℝ) else 0 := by
  classical
  simp only [singletonPMF, PMF.ofFinset_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  rw [ENNReal.toReal_ofReal (by positivity)]

private theorem singletonPMF_support (n : ℕ) (hn : n ≠ 0) :
    (singletonPMF n hn).support ⊆ (singletonFamily n : Set (Finset (Fin n))) := by
  classical
  intro A hA
  exact ((PMF.mem_support_ofFinset_iff _ _ A).mp hA).1

private theorem singletonPMF_spread (n : ℕ) (hn : n ≠ 0) : (singletonPMF n hn).IsSpread n := by
  classical
  apply (PMF.isSpread_iff_sum _ _).mpr
  intro S
  simp only [singletonPMF_apply_real]
  by_cases hS0 : S.card = 0
  · have hS := card_eq_zero.mp hS0
    subst S
    simp only [empty_subset, ite_true, card_empty, pow_zero]
    rw [← sum_filter]
    have hfilter : univ.filter (fun A ↦ A ∈ singletonFamily n) = singletonFamily n := by
      ext A
      simp
    rw [hfilter]
    simp [card_singletonFamily, hn]
  by_cases hS1 : S.card = 1
  · rw [sum_eq_single S]
    · simp [singletonFamily, hS1]
    · intro A _ hAS
      by_cases hsub : S ⊆ A
      · have hnot : A ∉ singletonFamily n := fun hA ↦ hAS <|
          (eq_of_subset_of_card_le hsub (by rw [(mem_powersetCard.mp hA).2, hS1])).symm
        simp [hsub, hnot]
      · simp [hsub]
    · simp
  · have hzero : (∑ A, if S ⊆ A then
        if A ∈ singletonFamily n then 1 / (n : ℝ) else 0 else 0) = 0 := by
      apply sum_eq_zero
      intro A _
      by_cases hsub : S ⊆ A
      · have hnot : A ∉ singletonFamily n := by
          intro hA
          have hA1 := (mem_powersetCard.mp hA).2
          have hcard := card_le_card hsub
          omega
        simp [hsub, hnot]
      · simp [hsub]
    rw [hzero]
    positivity

-- A uniform PMF on the two singleton subsets of a two-element ground set is 2-spread.
private theorem twoSingletons_spread : (singletonPMF 2 (by decide)).IsSpread 2 :=
  singletonPMF_spread 2 (by decide)

-- A point mass on a nonempty set is not 2-spread.
private theorem singletonPointMass_not_spread : ¬ (PMF.pure ({0} : Finset (Fin 2))).IsSpread 2 := by
  intro h
  have hbound := h.toReal_toOuterMeasure_le ({0} : Finset (Fin 2))
  have hmem : ({0} : Finset (Fin 2)) ∈ {A | ({0} : Finset (Fin 2)) ⊆ A} := by simp
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left hmem] at hbound
  norm_num at hbound

private abbrev largeSize : ℕ := 268435456

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- A fair random subset contains a member of this singleton family with probability at least 9/10.
private theorem spread_containment_singleton_family :
    (9 / 10 : ℝ) ≤ setBer((Set.univ : Set (Fin largeSize)), half).real
      {s | ∃ A ∈ singletonFamily largeSize, (A : Set (Fin largeSize)) ⊆ s} := by
  refine Finset.spread_containment_of_le (singletonFamily largeSize) 2 largeSize
    (by decide) (by norm_num [largeSize]) ?_
    ⟨_, singletonPMF_spread largeSize (by decide), singletonPMF_support largeSize (by decide)⟩ half ?_
  · intro A hA
    rw [(mem_powersetCard.mp hA).2]
    decide
  · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog
    norm_num [half, largeSize]
    linarith

end SpreadLemmaTests
