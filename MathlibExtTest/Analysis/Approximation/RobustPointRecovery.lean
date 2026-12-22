/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.RobustPointRecovery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation Set Filter Topology

-- One of the three readings can be arbitrary. Two candidate reliable pairs may
-- have only the most distant site in common.
example (R : ℝ) (hR : 0 ≤ R) :
    (∃ E : (Fin 3 → ℝ) → ℝ, ∀ (y : Fin 3 → ℝ) (f : ℝ → ℝ), LipschitzWith 1 f →
      (∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → |f i.val - y i| ≤ 0) → |E y - f 0| ≤ R) ↔
    2 ≤ R := by
  let good := range fun j : Fin 3 => {i | i ≠ j}
  have crit := exists_robust_point_estimator_iff (fun i : Fin 3 => (i.val : ℝ)) 0
    (fun _ => 0) (fun _ => le_rfl) good hR
  have good_iff (P : Set (Fin 3) → Prop) :
      (∃ A ∈ good, P A) ↔ ∃ j : Fin 3, P {i | i ≠ j} := by
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, ⟨j, rfl⟩, hj⟩
  simp only [good_iff] at crit
  simp only [good, forall_mem_range, mem_ofPred_eq, mem_inter_iff] at crit
  rw [crit]
  constructor
  · intro h
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨i, ⟨hi, hj⟩, hcost⟩ := h 0 1 δ hδ
    have htwo : i.val = 2 := by omega
    norm_num [htwo, Real.dist_eq] at hcost
    exact hcost.le
  · intro h j k δ hδ
    have pick : ∃ i : Fin 3, i ≠ j ∧ i ≠ k := by
      by_cases h₀ : (0 : Fin 3) ≠ j ∧ (0 : Fin 3) ≠ k
      · exact ⟨0, h₀⟩
      by_cases h₁ : (1 : Fin 3) ≠ j ∧ (1 : Fin 3) ≠ k
      · exact ⟨1, h₁⟩
      exact ⟨2, by omega⟩
    obtain ⟨i, hi⟩ := pick
    refine ⟨i, hi, ?_⟩
    have hi₂ : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    simp only [Real.dist_eq, sub_zero, Nat.abs_cast, add_zero]
    linarith

-- Infinitely many exact observations, none at the query point, give error zero.
example : ∃ E : (ℕ → ℝ) → ℝ, ∀ (y : ℕ → ℝ) (f : ℝ → ℝ), LipschitzWith 1 f →
    (∀ n : ℕ, |f (1 / (n + 1 : ℝ)) - y n| ≤ 0) → |E y - f 0| ≤ 0 := by
  have crit := exists_robust_point_estimator_iff (fun n : ℕ => 1 / (n + 1 : ℝ)) 0
    (fun _ => 0) (fun _ => le_rfl) {univ} (le_refl 0)
  simp only [mem_singleton_iff, exists_eq_left, forall_eq, mem_inter_iff, mem_univ,
    true_implies, true_and] at crit
  apply crit.mpr
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
  exact ⟨n, by simpa using hn⟩

end MathlibExtTest.Analysis.Approximation
