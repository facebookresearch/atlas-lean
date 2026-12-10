/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Topology.Algebra.Ring.Real
import MathlibExt.Topology.Order.LowerLimitDSpace

/-! Client tests for the D-space API and the countable Sorgenfrey power. -/

open Set Filter Topology TopologicalSpace

section Discrete

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private theorem bool_isDSpace : (⊥ : TopologicalSpace Bool).IsDSpace := by
  apply isDSpace_iff_exists_closed_discrete_kernel.mpr
  intro U hU
  exact ⟨univ, isClosed_univ, isDiscrete_univ_iff.mpr inferInstance,
    fun x => ⟨x, mem_univ x, mem_of_mem_nhds (hU x)⟩⟩

-- With singleton assignments the kernel must contain both points.
private theorem bool_singleton_kernel : ∃ D : Set Bool, IsClosed D ∧ IsDiscrete D ∧ true ∈ D ∧ false ∈ D := by
  have hU (x : Bool) : ({x} : Set Bool) ∈ 𝓝 x := (isOpen_discrete _).mem_nhds (mem_singleton x)
  obtain ⟨D, hDc, hDd, hD⟩ :=
    isDSpace_iff_exists_closed_discrete_kernel.mp bool_isDSpace (fun x => {x}) hU
  have all_mem (x : Bool) : x ∈ D := by
    obtain ⟨d, hd, hxd⟩ := hD x
    exact (mem_singleton_iff.mp hxd).symm ▸ hd
  exact ⟨D, hDc, hDd, all_mem true, all_mem false⟩

end Discrete

section SorgenfreyPower

local instance : TopologicalSpace (ℕ → ℝ) :=
  @Pi.topologicalSpace ℕ (fun _ => ℝ) (fun _ => Topology.lower ℝ ⊓ Topology.upperSet ℝ)

private def firstCoordNbhd (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {y | y 0 ∈ Ico (x 0) (x 0 + 1)}

-- A proper cylinder assignment gives a covering kernel. Its left endpoint belongs to
-- the assigned set, and the right endpoint is excluded.
private theorem sorgenfrey_cylinder_kernel : ∃ D : Set (ℕ → ℝ), IsClosed D ∧ IsDiscrete D ∧
    (∀ x, ∃ d ∈ D, x ∈ firstCoordNbhd d) ∧
    ∀ x, x ∈ firstCoordNbhd x ∧ (fun _ => x 0 + 1) ∉ firstCoordNbhd x := by
  have hn (x : ℕ → ℝ) : x ∈ firstCoordNbhd x := ⟨le_rfl, lt_add_one _⟩
  have hopen (x : ℕ → ℝ) : IsOpen (firstCoordNbhd x) := by
    let : TopologicalSpace ℝ := Topology.lower ℝ ⊓ Topology.upperSet ℝ
    have hi : IsOpen (Ici (x 0)) :=
      (inf_le_right : (inferInstance : TopologicalSpace ℝ) ≤ Topology.upperSet ℝ)
        _ (IsUpperSet.Ici _)
    have hj : IsOpen (Iio (x 0 + 1)) :=
      (inf_le_left : (inferInstance : TopologicalSpace ℝ) ≤ Topology.lower ℝ)
        _ (by rw [← compl_Ici]; exact GenerateOpen.basic _ ⟨_, rfl⟩)
    have hc : IsOpen (Ico (x 0) (x 0 + 1)) := by
      rw [← Ici_inter_Iio]
      exact hi.inter hj
    exact hc.preimage (continuous_apply 0)
  obtain ⟨D, hDc, hDd, hD⟩ :=
    isDSpace_iff_exists_closed_discrete_kernel.mp isDSpace_nat_fun_lower_inf_upperSet
      firstCoordNbhd (fun x => (hopen x).mem_nhds (hn x))
  exact ⟨D, hDc, hDd, hD, fun x => ⟨hn x, fun h => lt_irrefl _ h.2⟩⟩

end SorgenfreyPower

-- Standalone negative control for the real topology inferred by an importing client.
private theorem usualReal_Ico_not_open : ¬ IsOpen (Ico (0 : ℝ) 1) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨le_rfl, zero_lt_one⟩
  have hmem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  exact (not_le.mpr (by linarith : -(ε / 2) < 0)) (hball hmem).1
