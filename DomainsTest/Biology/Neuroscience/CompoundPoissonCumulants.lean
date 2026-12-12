/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.CompoundPoissonCumulants
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Tests for compound Poisson coincidence orders -/

@[expose] public section

open Neuroscience.CompoundPoisson Finset
open scoped NNReal

private def pair : Group 3 := ⟨{0, 1}, by decide⟩

private noncomputable def pairRate (M : Group 3) : ℝ≥0 := if M = pair then 2 else 0

private lemma sum_pairRate (s : Finset (Group 3)) :
    ∑ M ∈ s, (pairRate M : ℝ) = if pair ∈ s then 2 else 0 := by
  calc
    _ = ∑ M ∈ s, (if M = pair then 2 else 0 : ℝ) := by
      refine sum_congr rfl fun M _ ↦ ?_
      by_cases h : M = pair <;> simp [pairRate, h]
    _ = _ := Finset.sum_ite_eq' s pair (fun _ ↦ (2 : ℝ))

-- A pair event induces singleton and pair correlations, but none among three neurons.
example : HasCorrelationOrder pairRate 1 1 ∧ HasCorrelationOrder pairRate 1 2 ∧
    ¬ HasCorrelationOrder pairRate 1 3 := by
  have pos : 0 < pairRate pair := by norm_num [pairRate]
  constructor
  · exact (hasCorrelationOrder_iff_group _ (by norm_num : (0 : ℝ≥0) < 1) (by decide)).2
      ⟨pair, by decide, pos⟩
  constructor
  · exact (hasCorrelationOrder_iff_group _ (by norm_num : (0 : ℝ≥0) < 1) (by decide)).2
      ⟨pair, by decide, pos⟩
  · intro h
    obtain ⟨M, hM, hr⟩ := (hasCorrelationOrder_iff_group _ (by norm_num) (by decide)).1 h
    by_cases he : M = pair
    · subst M
      exact (by decide : ¬ 3 ≤ pair.val.card) hM
    · simp [pairRate, he] at hr

-- Repeating one of the two participating coordinates does not change the shared rate.
example : mixedCumulant pairRate 3 (fun _ : Fin 4 ↦ (0 : Fin 3)) = 6 := by
  rw [mixedCumulant_eq, sum_pairRate, ite_eq_left (by decide)]
  norm_num

-- Order one is present even though the amplitude distribution is concentrated at two.
example : amplitudeMass pairRate 1 = 0 ∧ amplitudeMass pairRate 2 = 1 := by
  have hc : pair.val.card = 2 := by decide
  norm_num [amplitudeMass, sum_pairRate, hc]

-- Even a positive-rate coincidence disappears if the bin has zero width.
example {N k : ℕ} (r : Group N → ℝ≥0) (J : Fin (k + 1) → Fin N) :
    mixedCumulant r 0 J = 0 := by simp [mixedCumulant_eq]

-- At zero carrier rate the totalized amplitudes are not a probability distribution.
example (l : ℕ) : amplitudeMass (fun _ : Group 3 ↦ 0) l = 0 := by simp [amplitudeMass]

-- The count jumps by two, so its third cumulant is 2³ times the group rate at unit width.
example : iteratedDeriv 3 (fun t ↦ countCGF pairRate 1 (fun _ ↦ t)) 0 = 16 := by
  rw [populationCumulant_eq pairRate 1 2, Finset.sum_eq_single pair]
  · norm_num [pairRate, show pair.val.card = 2 by decide]
  · exact fun M _ hM ↦ by simp [pairRate, hM]
  · simp
