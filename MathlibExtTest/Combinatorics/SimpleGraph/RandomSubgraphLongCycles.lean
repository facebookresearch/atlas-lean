/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RandomSubgraphLongCycles
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

open Filter MeasureTheory SimpleGraph unitInterval
open scoped Topology

set_option linter.privateModule false

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- Complete graphs of order i + 1 and fixed retention probability 1/2 satisfy the hypotheses.
private theorem completeGraphs_half_tendsto :
    Tendsto (fun i : ℕ ↦ (binomialRandom (Fin (i + 1)) half).real
      {H | ∃ v, ∃ c : H.Walk v v, c.IsCycle ∧ (1 / 2 : ℝ) * i ≤ (c.length : ℝ)})
      atTop (𝓝 1) := by
  have hk : Tendsto (fun i : ℕ ↦ i) atTop atTop := tendsto_id
  have hω : Tendsto (fun i : ℕ ↦ (i : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hdegree (i : ℕ) : i ≤ (⊤ : SimpleGraph (Fin (i + 1))).minDegree := by simp
  have hp : ∀ i : ℕ, (i : ℝ) / 2 / i ≤ (half : ℝ) := by
    intro i
    rw [div_right_comm]
    by_cases hi : i = 0
    · simp [hi, half]
    · rw [div_self (Nat.cast_ne_zero.mpr hi)]
      rfl
  have h := tendsto_binomialRandom_real_exists_isCycle_length_ge_of_minDegree
    (n := fun i ↦ i + 1) (fun i ↦ i) (fun _ ↦ ⊤) (fun _ ↦ half) (fun i ↦ (i : ℝ) / 2) (1 / 2)
    (by norm_num) hk hω hdegree hp
  have hhalf : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [hhalf] at h
  refine h.congr' (Filter.Eventually.of_forall fun i ↦
    congrArg (fun s ↦ (binomialRandom (Fin (i + 1)) half).real s) ?_)
  apply Set.ext
  intro H
  exact Iff.of_eq (congrArg (fun G ↦ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ (1 / 2 : ℝ) * i ≤ (c.length : ℝ))
    (top_inf_eq H))

-- Full retention of a noncomplete host hits the exact length of its four-cycle.
private theorem cycleGraph_four_full_retention :
    (binomialRandom (Fin 4) 1).real
      {H | ∃ v, ∃ c : (cycleGraph 4 ⊓ H).Walk v v, c.IsCycle ∧ (4 : ℝ) ≤ (c.length : ℝ)} = 1 := by
  have htop : (⊤ : SimpleGraph (Fin 4)) ∈
      {H | ∃ v, ∃ c : (cycleGraph 4 ⊓ H).Walk v v, c.IsCycle ∧ (4 : ℝ) ≤ (c.length : ℝ)} := by
    let h : cycleGraph 4 ≤ cycleGraph 4 ⊓ ⊤ := by simp
    exact ⟨0, (cycleGraph.cycle 1).mapLe h, (cycleGraph.isCycle_cycle (n := 1)).mapLe h, by simp⟩
  rw [binomialRandom_one, measureReal_def, Measure.dirac_apply_of_mem htop, ENNReal.toReal_one]

-- Even full retention gives no cycle when the host has no edges.
private theorem empty_host_full_retention :
    (binomialRandom (Fin 4) 1).real
      {H | ∃ v, ∃ c : ((⊥ : SimpleGraph (Fin 4)) ⊓ H).Walk v v,
        c.IsCycle ∧ (0 : ℝ) ≤ (c.length : ℝ)} = 0 := by
  have hempty : {H | ∃ v, ∃ c : ((⊥ : SimpleGraph (Fin 4)) ⊓ H).Walk v v,
      c.IsCycle ∧ (0 : ℝ) ≤ (c.length : ℝ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro H ⟨v, c, hc, _⟩
    have h : (⊥ : SimpleGraph (Fin 4)) ⊓ H ≤ ⊥ := inf_le_left
    exact (hc.mapLe h).not_nil ((c.mapLe h).nil_of_bot)
  rw [hempty, measureReal_empty]
