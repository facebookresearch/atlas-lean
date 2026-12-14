/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ContinuousMap.CompactNorming.Universal
public import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Moving unit spikes on a countable discrete domain
-/

public noncomputable section
open Set Function Topology Filter Metric BoundedContinuousFunction
open scoped unitInterval BoundedContinuousFunction
namespace ContinuousMap.CompactNorming

@[expose]
def spike (n : ℕ) : C(ℕ, I) := ⟨fun k => if k = n then 1 else 0,continuous_of_discreteTopology⟩

lemma spike_sup (n : ℕ) : dist (pack ℕ (spike n)) (pack ℕ (const ℕ 0)) = 1 :=
  packed_zero_dist (x := n) (by simp [spike])

lemma pair_spikes {m n : ℕ} (h : m ≠ n) : dist (pack ℕ (spike m)) (pack ℕ (spike n)) = 1 := by
  apply le_antisymm ((BoundedContinuousFunction.dist_le zero_le_one).mpr fun _ => interval_bound ..)
  have e := dist_coe_le_dist (f := pack ℕ (spike m)) (g := pack ℕ (spike n)) m
  change dist (if m = m then (1:I) else 0) (if m = n then 1 else 0) ≤ _ at e
  norm_num [h,Subtype.dist_eq] at e; exact e

lemma spike_limit : Tendsto spike atTop (𝓝 (const ℕ 0)) := by
  apply (homeoFnOfDiscrete (X := ℕ) (Y := I)).isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr; intro k
  apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop k] with n hn
  change (0 : I) = if k = n then 1 else 0; simp [hn.ne]

/-- **Moving unit spikes distinguish compact-open convergence from uniform convergence.**
On the discrete natural numbers let the $n$th interval-valued map be one at $n$ and zero
elsewhere. These maps converge to zero compact-open, yet each has sup distance one from zero
and any two distinct spikes have sup distance one. Consequently the compact-open and sup
topologies on these bounded maps differ.

Source: Finding a pair of spaces where the two topologies differ is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. The example and its stronger conclusions are derived here. -/
theorem spike_example : Tendsto spike atTop (𝓝 (const ℕ 0)) ∧
    (∀ n, dist (pack ℕ (spike n)) (pack ℕ (const ℕ 0)) = 1) ∧
    (∀ ⦃m n⦄, m ≠ n → dist (pack ℕ (spike m)) (pack ℕ (spike n)) = 1) ∧
    ¬ IsEmbedding (BoundedContinuousFunction.toContinuousMap : (ℕ →ᵇ I) → C(ℕ, I)) := by
  exact ⟨spike_limit,spike_sup,fun {_ _} h => pair_spikes h,
    fun h => not_compactSpace_iff.mpr inferInstance ((regular_iff ℕ).mp h)⟩

lemma sup_not_compact : ¬ CompactSpace (ℕ →ᵇ I) := by
  intro h; obtain ⟨v,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun n => pack ℕ (spike n))
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (1/3) (by norm_num)
  have p := dist_triangle_right (pack ℕ (spike (φ N))) (pack ℕ (spike (φ (N+1)))) v
  rw [pair_spikes (hφ (Nat.lt_succ_self N)).ne] at p
  have a : dist (pack ℕ (spike (φ N))) v < 1/3 := hN N le_rfl
  have b : dist (pack ℕ (spike (φ (N+1)))) v < 1/3 := hN (N+1) (by omega)
  linarith

/-- **The compact-open interval cube is not homeomorphic to the sup-metric cube.**
Every function from the discrete naturals to the unit interval is bounded and continuous.
The compact-open space of these maps is compact, whereas the sup-metric space on the same
functions is not compact. There is therefore no homeomorphism between the two spaces.

Source: Finding a pair of spaces where the two topologies differ is posed as an exercise in
O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§25x, 25.Lx, printed p. 137. The example and its stronger conclusions are derived here. -/
theorem not_homeomorphic : CompactSpace C(ℕ, I) ∧ ¬ CompactSpace (ℕ →ᵇ I) ∧
    IsEmpty (C(ℕ, I) ≃ₜ (ℕ →ᵇ I)) := by
  have := (homeoFnOfDiscrete (X := ℕ) (Y := I)).symm.compactSpace
  exact ⟨this,sup_not_compact,⟨fun e => sup_not_compact e.compactSpace⟩⟩

end ContinuousMap.CompactNorming
