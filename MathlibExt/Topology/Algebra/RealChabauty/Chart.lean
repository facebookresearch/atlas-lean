/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.RealChabauty.Incidence
import Mathlib.Tactic

/-!
# The spacing homeomorphism for the real line
-/

public noncomputable section

open Set Function Filter Topology
open scoped ENNReal Topology
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted

namespace Topology.RealChabauty

local notation "C" => {H : Subgroup (Multiplicative ℝ) // IsClosed (H : Set (Multiplicative ℝ))}
attribute [local instance] chabautyTopology

lemma hits_at_zero (U : Set ℝ) (op : IsOpen U) (x : ℝ) (hx : x ∈ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ≥0∞), grid t ∈ hits U := by
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  filter_upwards [gt_mem_nhds (ENNReal.ofReal_pos.mpr pos)] with t lt
  by_cases z : t = 0
  · subst t; rw [at_zero]; exact ⟨x, trivial, hx⟩
  have fin := lt_top_of_lt lt; have hp := ENNReal.toReal_pos z fin.ne
  have bound := (ENNReal.toReal_lt_toReal fin.ne ENNReal.ofReal_ne_top).mpr lt
  rw [ENNReal.toReal_ofReal pos.le] at bound
  let n : ℤ := ⌊x / t.toReal⌋
  simp only [grid, z, ite_false]; refine ⟨n * t.toReal, (mem_lattice ..).mpr ⟨n, rfl⟩, ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (Int.sub_floor_div_mul_nonneg x hp)]
  exact (Int.sub_floor_div_mul_lt x hp).trans bound

lemma grid_continuous : Continuous grid := by
  apply continuous_iff_continuousAt.mpr; intro s; apply convergence.mpr; constructor
  · intro K c miss; exact (miss_open_of_graph spacing_incident K c).mem_nhds miss
  · intro U op ⟨x, hx, inU⟩; by_cases zero : s = 0
    · subst s; exact hits_at_zero U op x inU
    by_cases top : s = ∞
    · subst s; rw [at_infty] at hx; change x = 0 at hx; subst x
      exact Eventually.of_forall fun t => ⟨0, (carrier _).zero_mem, inU⟩
    simp only [grid, zero, ite_false] at hx; obtain ⟨n, hn⟩ := (mem_lattice ..).mp hx
    have near : Tendsto (fun t : ℝ≥0∞ => (n : ℝ) * t.toReal) (𝓝 s) (𝓝 x) :=
      hn ▸ tendsto_const_nhds.mul (ENNReal.tendsto_toReal top)
    filter_upwards [near (op.mem_nhds inU), isOpen_compl_singleton.mem_nhds zero] with t mem nz
    change t ≠ 0 at nz; refine ⟨n * t.toReal, ?_, mem⟩
    simp only [grid, nz, ite_false]; exact (mem_lattice ..).mpr ⟨n, rfl⟩

@[expose]
noncomputable def chart : ℝ≥0∞ ≃ₜ C := by
  letI := hausdorff
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective grid grid_bijective)
    grid_continuous

lemma chart_read (t : ℝ≥0∞) : chart t = grid t := rfl

/-- **The closed subgroups of the real line form a marked Chabauty interval.**
The extended nonnegative line is homeomorphic to the space of closed real subgroups in the
hit-open, miss-compact topology. Zero goes to the whole line, infinity to the zero subgroup,
and each positive real number goes to the subgroup of its integer multiples.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′1x, 28.6x–28.9x, printed p. 151, for context on closed subgroups only.
The spacing description is classical and is not stated in those exercises. -/
theorem marked_interval : ∃ e : ℝ≥0∞ ≃ₜ C, e 0 = line ∧ e ∞ = origin ∧
    ∀ a : ℝ, 0 < a → e (ENNReal.ofReal a) = lattice a :=
  ⟨chart, at_zero, at_infty, fun _ => at_spacing⟩

end Topology.RealChabauty
