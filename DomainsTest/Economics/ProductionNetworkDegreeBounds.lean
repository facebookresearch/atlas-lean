/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionNetworkDegreeBounds
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Tests for geometric production-network degree bounds

The degree bounds applied to the geometric expenditure instance
`α i j = (1 / 2) ^ j`, both with the full network `S n i = Finset.Icc 1 n`
and with a sparse sub-network linking only to industry `1`.
The row sums equal `1`, the average outdegrees are eventually constant, and all
three conclusions hold nontrivially; on the sparse network the outdegree of
industry `2` has limsup strictly below its exogenous average.

## Main results

* `DomainsTest.Economics.ProductionNetworkDegreeBounds.geoAlpha`:
  the geometric expenditures `(1 / 2) ^ j`.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.geoNet`:
  the full network.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.geoBar`:
  the exogenous average outdegrees of the geometric instance.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.indegree_sSup_geometric`:
  the `sSup` indegree bound on the geometric instance.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.indegree_tendsto_geometric`:
  pointwise convergence of indegrees to `0`, from uniformity.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.outdegree_limsup_geometric`:
  the outdegree limsup bound on the geometric instance.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.outdegree_limit_le_geometric`:
  on the geometric instance, if the normalized outdegree of industry `1`
  converges to `L`, then `L ≤ geoBar 1`.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.sparseNet`:
  the sparse network linking every industry only to industry `1`.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.indegree_sSup_sparse`:
  the `sSup` indegree bound on the sparse-network instance.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.outdegree_limsup_sparse`:
  the outdegree limsup bound on the sparse-network instance.
* `DomainsTest.Economics.ProductionNetworkDegreeBounds.outdegree_sparse_two_strict`:
  on the sparse network, industry `2` is never linked to, so its outdegree
  limsup is strictly below the exogenous average.
-/

public section

open Filter Topology WantedExt.Economics.ProductionNetworkDegreeBoundsWanted

namespace DomainsTest.Economics.ProductionNetworkDegreeBounds

/-- Geometric expenditures: `geoAlpha i j = (1 / 2) ^ j` for every industry `i`. -/
noncomputable def geoAlpha : ℕ → ℕ → ℝ := fun _ j => (1 / 2 : ℝ) ^ j

/-- The full network: every industry links to every industry. -/
def geoNet : ℕ → ℕ → Finset ℕ := fun n _ => Finset.Icc 1 n

/-- A sparse network: every industry links only to industry `1`. -/
def sparseNet : ℕ → ℕ → Finset ℕ := fun n _ => {1} ∩ Finset.Icc 1 n

/-- Exogenous average outdegrees of the geometric instance. -/
noncomputable def geoBar : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j

/-- Nonnegativity of the geometric expenditures. -/
private theorem geoNonneg : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → 0 ≤ geoAlpha i j := by
  intro i j _ _
  simp only [geoAlpha]
  exact pow_nonneg (by norm_num) j

/-- The rows of the geometric instance are summable with sum at most `1`. -/
private theorem geoSummable : ∀ i : ℕ, 1 ≤ i →
    Summable (fun j : ℕ => geoAlpha i (j + 1)) ∧
      (∑' j, geoAlpha i (j + 1)) ≤ 1 := by
  intro i _
  have hS : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
    simpa [pow_succ'] using Summable.mul_left (1 / 2 : ℝ) summable_geometric_two
  have hT : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
    simp only [pow_succ', tsum_mul_left, tsum_geometric_two]
    norm_num
  refine ⟨?_, ?_⟩
  · simpa [geoAlpha] using hS
  · simpa [geoAlpha] using hT.le

/-- The average exogenous outdegrees of the geometric instance tend to `geoBar`. -/
private theorem geoAvg : ∀ j : ℕ, 1 ≤ j →
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, geoAlpha i j) / n) atTop
      (𝓝 (geoBar j)) := by
  intro j _
  have heq : (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, geoAlpha i j) / (n : ℝ)) =ᶠ[atTop]
      (fun _ => geoBar j) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (∑ i ∈ Finset.Icc 1 n, geoAlpha i j) / (n : ℝ) = geoBar j
    simp only [geoAlpha, geoBar]
    rw [Finset.sum_const, Nat.card_Icc]
    have hcard : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hcard, nsmul_eq_mul, div_eq_iff hn0]
    exact mul_comm _ _
  exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds

/-- The degree bounds instantiated at the geometric instance with `θ = 1`. -/
private theorem geoBounds :
    (∀ n, sSup (Set.range (fun i => normalizedIndegree geoAlpha geoNet n i)) ≤ 1 / n) ∧
    TendstoUniformly (fun n : ℕ => fun i : ℕ => normalizedIndegree geoAlpha geoNet n i)
      (fun _ => 0) atTop ∧
    ∀ j, 1 ≤ j →
      Filter.limsup (fun n => normalizedOutdegree geoAlpha geoNet n j) atTop ≤ geoBar j := by
  have hnet : ∀ n i j : ℕ, j ∈ geoNet n i → 1 ≤ j ∧ j ≤ n := by
    intro n i j hj
    simp only [geoNet, Finset.mem_Icc] at hj
    exact hj
  exact productionNetwork_indegreeOutdegreeBounds 1 (by norm_num) geoAlpha geoNonneg
    geoSummable geoBar geoAvg geoNet hnet

/-- The degree bounds instantiated at the geometric instance with the sparse
network and `θ = 1`. -/
private theorem sparseBounds :
    (∀ n, sSup (Set.range (fun i => normalizedIndegree geoAlpha sparseNet n i)) ≤ 1 / n) ∧
    TendstoUniformly (fun n : ℕ => fun i : ℕ => normalizedIndegree geoAlpha sparseNet n i)
      (fun _ => 0) atTop ∧
    ∀ j, 1 ≤ j →
      Filter.limsup (fun n => normalizedOutdegree geoAlpha sparseNet n j) atTop ≤ geoBar j := by
  have hnet : ∀ n i j : ℕ, j ∈ sparseNet n i → 1 ≤ j ∧ j ≤ n := by
    intro n i j hj
    simp only [sparseNet, Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc] at hj
    exact hj.2
  exact productionNetwork_indegreeOutdegreeBounds 1 (by norm_num) geoAlpha geoNonneg
    geoSummable geoBar geoAvg sparseNet hnet

/-- The `sSup` indegree bound on the geometric instance with `θ = 1`. -/
theorem indegree_sSup_geometric (n : ℕ) :
    sSup (Set.range (fun i => normalizedIndegree geoAlpha geoNet n i)) ≤ 1 / n :=
  geoBounds.1 n

/-- Pointwise convergence of indegrees to `0` on the geometric instance, from
the uniform convergence part of
`WantedExt.Economics.ProductionNetworkDegreeBoundsWanted.productionNetwork_indegreeOutdegreeBounds`.
-/
theorem indegree_tendsto_geometric (i : ℕ) :
    Tendsto (fun n => normalizedIndegree geoAlpha geoNet n i) atTop (𝓝 0) :=
  TendstoUniformly.tendsto_at geoBounds.2.1 i

/-- The outdegree limsup bound on the geometric instance. -/
theorem outdegree_limsup_geometric (j : ℕ) (hj : 1 ≤ j) :
    Filter.limsup (fun n => normalizedOutdegree geoAlpha geoNet n j) atTop ≤ geoBar j :=
  geoBounds.2.2 j hj

/-- On the geometric instance, if the normalized outdegree of industry `1`
converges to `L`, then `L ≤ geoBar 1`. -/
theorem outdegree_limit_le_geometric (L : ℝ)
    (h : Tendsto (fun n => normalizedOutdegree geoAlpha geoNet n 1) atTop (𝓝 L)) :
    L ≤ geoBar 1 := by
  have hlim := Filter.Tendsto.limsup_eq h
  have h3 := geoBounds.2.2 1 le_rfl
  rw [hlim] at h3
  exact h3

/-- The `sSup` indegree bound on the sparse-network instance with `θ = 1`. -/
theorem indegree_sSup_sparse (n : ℕ) :
    sSup (Set.range (fun i => normalizedIndegree geoAlpha sparseNet n i)) ≤ 1 / n :=
  sparseBounds.1 n

/-- The outdegree limsup bound on the sparse-network instance. -/
theorem outdegree_limsup_sparse (j : ℕ) (hj : 1 ≤ j) :
    Filter.limsup (fun n => normalizedOutdegree geoAlpha sparseNet n j) atTop ≤ geoBar j :=
  sparseBounds.2.2 j hj

/-- On the sparse network, industry `2` is never linked to, so its normalized
outdegree is always `0` and its limsup is strictly below the exogenous average. -/
theorem outdegree_sparse_two_strict :
    Filter.limsup (fun n => normalizedOutdegree geoAlpha sparseNet n 2) atTop < geoBar 2 := by
  have hmask : ∀ n i : ℕ, maskedExpenditure geoAlpha sparseNet n i 2 = 0 := by
    intro n i
    have h2 : 2 ∉ sparseNet n i := by
      intro hcon
      simp only [sparseNet, Finset.mem_inter, Finset.mem_singleton] at hcon
      exact absurd hcon.1 (by norm_num)
    simp [maskedExpenditure, h2]
  have hpt : ∀ n : ℕ, normalizedOutdegree geoAlpha sparseNet n 2 = 0 := by
    intro n
    unfold normalizedOutdegree
    split_ifs with h
    · have hsum :
        (∑ i ∈ Finset.Icc 1 n, maskedExpenditure geoAlpha sparseNet n i 2) = 0 :=
        Finset.sum_eq_zero (fun i _ => hmask n i)
      rw [hsum]
      exact zero_div _
    · rfl
  have hT : Tendsto (fun n => normalizedOutdegree geoAlpha sparseNet n 2) atTop (𝓝 0) := by
    simp only [hpt]
    exact tendsto_const_nhds
  have hlim := Filter.Tendsto.limsup_eq hT
  rw [hlim]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 := pow_pos (by norm_num) 2
  simpa only [geoBar] using hpos

end DomainsTest.Economics.ProductionNetworkDegreeBounds
