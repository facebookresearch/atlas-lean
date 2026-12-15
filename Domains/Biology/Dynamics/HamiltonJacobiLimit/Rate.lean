/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Rates for convergence in probability

Draft. If `g k → 0` in probability, there are deterministic levels `r k → 0` such that the
probability that `g k` exceeds `r k` tends to `0`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Rate

theorem exists_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : ℕ → Ω → ℝ)
    (hg : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => P {ω | ε ≤ g k ω}) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun k => P {ω | r k ≤ g k ω}) atTop (𝓝 0) := by
  classical
  have hN : ∀ j : ℕ, ∃ N, ∀ k ≥ N,
      P {ω | 1 / ((j : ℝ) + 1) ≤ g k ω} ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have := (ENNReal.tendsto_nhds_zero.1 (hg _ hpos)) (ENNReal.ofReal (1 / ((j : ℝ) + 1)))
      (ENNReal.ofReal_pos.2 hpos)
    exact eventually_atTop.1 this
  choose N hN using hN
  -- A monotone majorant of `N`.
  let N' : ℕ → ℕ := fun j => (Finset.range (j + 1)).sup N + j
  have hN'mono : Monotone N' := by
    intro a b hab
    simp only [N']
    have : (Finset.range (a + 1)).sup N ≤ (Finset.range (b + 1)).sup N :=
      Finset.sup_mono (Finset.range_subset_range.2 (by omega))
    omega
  have hNle : ∀ j, N j ≤ N' j := fun j =>
    (Finset.le_sup (f := N) (Finset.self_mem_range_succ j)).trans (Nat.le_add_right _ _)
  have hjle : ∀ j, j ≤ N' j := fun j => Nat.le_add_left _ _
  let J : ℕ → ℕ := fun k => Nat.findGreatest (fun j => N' j ≤ k) k
  have hJ : ∀ k, N' 0 ≤ k → N' (J k) ≤ k := fun k hk =>
    Nat.findGreatest_spec (P := fun j => N' j ≤ k) (Nat.zero_le k) hk
  have hJtend : Tendsto J atTop atTop := by
    refine tendsto_atTop_atTop.2 fun j0 => ⟨N' j0, fun k hk => ?_⟩
    exact Nat.le_findGreatest ((hjle j0).trans hk) hk
  refine ⟨fun k => 1 / ((J k : ℝ) + 1), fun k => by positivity, ?_, ?_⟩
  · have h1 : Tendsto (fun k => ((J k : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hJtend)
    refine h1.inv_tendsto_atTop.congr' (Eventually.of_forall fun k => ?_)
    simp [one_div]
  · have hε : Tendsto (fun k => ENNReal.ofReal (1 / ((J k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ((J k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hJtend)
      have h2 : Tendsto (fun k => 1 / ((J k : ℝ) + 1)) atTop (𝓝 0) := by
        refine h1.inv_tendsto_atTop.congr' (Eventually.of_forall fun k => ?_)
        simp [one_div]
      simpa using ENNReal.tendsto_ofReal h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (N' 0)] with k hk
    exact hN (J k) k ((hNle _).trans (hJ k hk))

end Rate

end WantedExt.Biology.HamiltonJacobiLimitWanted
