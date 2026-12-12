/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.LowDimMultiLinkageGAC
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the Global Attractor Conjecture in stoichiometric dimension at most two

We instantiate `Domains.Biology.Dynamics.LowDimMultiLinkageGAC` on the network
`A ⇌ B, 2A ⇌ 2B`, which has two linkage classes (so the single-linkage-class theorem does not
apply) and a one-dimensional stoichiometric subspace, and we guard `#print axioms` on every main
theorem of the module, including the dimension-three results, now unconditional
(`edgeRepulsion_of_isWeaklyReversible`), and the Wanted form `tendsto_equilibrium_of_finrank_three`.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open Filter
open scoped Topology

namespace DomainsTest.Biology.Dynamics.LowDimMultiLinkageGAC

/-- `A ⇌ B` and `2A ⇌ 2B` (`0 = A`, `1 = B`): two linkage classes. -/
def twoClasses : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![1, 0], ![0, 1], ![2, 0], ![0, 2]]
  prod := ![![0, 1], ![1, 0], ![0, 2], ![2, 0]]

theorem twoClasses_complexBalanced :
    twoClasses.IsComplexBalanced (fun _ => 1) ![1, 1] := by
  classical
  intro z
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  by_cases h1 : z = ![1, 0] <;> by_cases h2 : z = ![0, 1] <;>
    by_cases h3 : z = ![2, 0] <;> by_cases h4 : z = ![0, 2] <;>
    simp_all [ReactionNetwork.rate, twoClasses, eq_comm]

theorem twoClasses_finrank : Module.finrank ℝ twoClasses.stoichiometricSubspace ≤ 2 :=
  (Submodule.finrank_le _).trans (by simp)

theorem twoClasses_equilibrium_two :
    twoClasses.massActionField (fun _ => 1) ![2, 2] = 0 := by
  ext s
  fin_cases s <;>
    simp [ReactionNetwork.massActionField, twoClasses, Fin.sum_univ_four, Fin.prod_univ_two]

theorem twoClasses_class_31 :
    (![2, 2] : Fin 2 → ℝ) - ![3, 1] ∈ twoClasses.stoichiometricSubspace := by
  have hmem : (fun s => (twoClasses.prod 0 s : ℝ) - twoClasses.src 0 s) ∈
      twoClasses.stoichiometricSubspace := Submodule.subset_span ⟨0, rfl⟩
  convert hmem using 1
  ext s
  fin_cases s <;> norm_num [twoClasses]

/-- Persistence and global attraction to `(2, 2)` for `A ⇌ B, 2A ⇌ 2B` from `(3, 1)`. -/
theorem twoClasses_global_attractor_31 :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![3, 1] ∧
      (∀ t, 0 ≤ t → HasDerivAt x (twoClasses.massActionField (fun _ => 1) (x t)) t) ∧
      (∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s) ∧
      Tendsto x atTop (𝓝 ![2, 2]) := by
  have hk : ∀ r : Fin 4, (0 : ℝ) < (fun _ => (1 : ℝ)) r := by simp
  have hc : ∀ s : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hx0 : ∀ s : Fin 2, (0 : ℝ) < (![3, 1] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  have hceq : ∀ s : Fin 2, (0 : ℝ) < (![2, 2] : Fin 2 → ℝ) s := by intro s; fin_cases s <;> norm_num
  obtain ⟨x, hx0eq, -, hderiv⟩ :=
    Domains.Biology.Dynamics.AndersonSingleLinkageGAC.exists_global_solution_of_isComplexBalanced
      twoClasses hk hc twoClasses_complexBalanced hx0
  have hpers := persistent_of_finrank_le_two twoClasses twoClasses_finrank hk hc
    twoClasses_complexBalanced hderiv (hx0eq ▸ hx0)
  have htend := tendsto_equilibrium_of_finrank_le_two twoClasses twoClasses_finrank hk hc
    twoClasses_complexBalanced hderiv (hx0eq ▸ hx0) hceq (hx0eq ▸ twoClasses_class_31)
    twoClasses_equilibrium_two
  exact ⟨x, hx0eq, hderiv, hpers, htend⟩

/-- The weighted degree lemma on `A ⇌ B, 2A ⇌ 2B` with transverse species `W = {A}` of weight `3`
(`A ≈ lam ^ 3`, `B ∈ [1, 2]`): the weighted `A`-mass `3 x_A` does not decrease for small `lam`. -/
theorem twoClasses_weighted_growth :
    ∃ δ > 0, ∀ (x : Fin 2 → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ s ∈ ({0} : Finset (Fin 2)), lam ^ (fun _ => 3) s * 1 ≤ x s ∧
        x s ≤ lam ^ (fun _ => 3) s * 1) →
      (∀ s ∉ ({0} : Finset (Fin 2)), 1 ≤ x s ∧ x s ≤ 2) →
        0 ≤ ∑ s ∈ ({0} : Finset (Fin 2)),
          ((fun _ => 3 : Fin 2 → ℕ) s : ℝ) * twoClasses.massActionField (fun _ => 1) x s :=
  exists_weighted_sum_massActionField_nonneg_of_bounds twoClasses
    (Domains.Biology.Dynamics.AndersonSingleLinkageGAC.isWeaklyReversible_of_isComplexBalanced
      twoClasses (k := fun _ => 1) (by simp) (cstar := ![1, 1])
      (by intro s; fin_cases s <;> norm_num)
      twoClasses_complexBalanced)
    (by simp) {0} (fun _ => 3) (fun _ _ => one_pos) (fun _ _ => zero_le_one) one_pos one_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirOf_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirOf_swap

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirOf_le_of_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirOf_le_of_rpow_le

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_le_dirOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_le_dirOf

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_corr_lip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_corr_lip

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.corrF_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.corrF_zero

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.pair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.pair_bounds

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_min_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_min_chain

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirWt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.dirWt_zero

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_dirWt_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_dirWt_mul

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_edge

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.edgeRepulsion_of_isWeaklyReversible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.edgeRepulsion_of_isWeaklyReversible

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_three_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_three_uncond

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_three_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_three_uncond

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.globalAttractor_of_finrank_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.globalAttractor_of_finrank_le_three

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_three

end DomainsTest.Biology.Dynamics.LowDimMultiLinkageGAC

/-! ### Axiom guards -/

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_pseudoHelmholtz_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_pseudoHelmholtz_lt

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_sum_massActionField_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_sum_massActionField_nonneg

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_finrank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_finrank_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.globalAttractor_of_finrank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.globalAttractor_of_finrank_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_proportional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_proportional

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_sum_massActionField_nonneg_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_sum_massActionField_nonneg_of_bounds

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_sum_massActionField_nonneg_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_sum_massActionField_nonneg_of_bounds

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_cone

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_transverseRepulsive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_transverseRepulsive

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_forall_clusterPt_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_forall_clusterPt_pos

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_persistent

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_le_three

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_finrank_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_finrank_le_three

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_three

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.tendsto_equilibrium_of_finrank_le_three

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.wΔ_pos_of_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.wΔ_pos_of_min

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.monomial_bounds_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.monomial_bounds_rpow

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_weighted_massActionField_nonneg_of_dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_weighted_massActionField_nonneg_of_dominant

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_min_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_min_family

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_weighted_massActionField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.sum_weighted_massActionField_eq

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_gap_of_wr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_gap_of_wr

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_nonneg_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_nonneg_near

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_mul_of_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_mul_of_sum_eq_zero

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_cone_generators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_cone_generators

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_cone_generators_of_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_cone_generators_of_finrank

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.quarter_le_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.quarter_le_left

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.quarter_le_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.quarter_le_right

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_ray_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_ray_left

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_ray_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.le_of_ray_right

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_breakpoint_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_breakpoint_chain

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_nonneg_of_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_weighted_nonneg_of_margin

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.cdeg_wt3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.cdeg_wt3

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.cdeg_dirWt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.cdeg_dirWt

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exponents_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exponents_near

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_direction_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.exists_direction_chain

/-! Section 13: dimension two without complex balance. -/

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_map_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_map_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.transverseRepulsive_of_finrank_le_two

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_forall_transverseRepulsive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.no_boundary_clusterPt_of_forall_transverseRepulsive

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_forall_clusterPt_pos_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_forall_clusterPt_pos_of_bounded

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_two_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_le_two_of_bounded

/--
info: 'Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Domains.Biology.Dynamics.LowDimMultiLinkageGAC.persistent_of_finrank_two
